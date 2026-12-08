#!/usr/bin/env python3
"""Stage 2 Calibration Benchmark for `lean-talmud`.

Evaluates two models (`gemini_3_flash` and `claude_sonnet_5_5`) on real primary Hebrew/Aramaic
amudim from the ingested Babylonian Talmud corpus across two tasks:

  1. Routing Calibration (15 stratified amudim across 11 tractates):
     7-way classification into {Liability, Deontic, Authority, Status, MetaRules, OtherHalakha, Aggadah},
     measuring exact accuracy, in-domain precision/recall, aggadah rejection, and projected cost across
     all 5,349 amudim of Bavli.

  2. Three-Pass Lean 4 Formalization Calibration (6 amudim x 3 samples x 2 models = 36 readings,
     each with up to 2 Lean compiler repair rounds):
     Measures first-pass compilation rate, post-repair compilation rate, verbatim Hebrew/Aramaic quote
     provenance rate, non-triviality rate, 3-reading agreement, aggadah false-positive rate, and exact
     token/USD cost per amud.
"""

from __future__ import annotations

import asyncio
import json
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAW_TEXTS = ROOT / "raw" / "texts"
OUT_DIR = ROOT / "data" / "calibration"

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model_batch import run_batch  # noqa: E402

from pplx.python.sdks.llm_api import (  # noqa: E402
    Client,
    Conversation,
    FinishReason,
    Identity,
    LLMAPIClient,
    ReasoningEffort,
    ResponseFormat,
    RoundRobinRetryPolicy,
    SamplingParams,
    StructuredOutputParams,
    ThinkingParams,
)
from pplx.python.sdks.llm_api.errors import ModelPoolExhaustedError  # noqa: E402

MODELS = ["gemini_3_flash", "claude_sonnet_5_5"]

VALID_LABELS = (
    "Liability",
    "Deontic",
    "Authority",
    "Status",
    "MetaRules",
    "OtherHalakha",
    "Aggadah",
)

KERNEL_SYMBOLS = {
    "Liability": [
        "TortCategory", "MishnahAv", "MavehReading", "avCovers", "TortProfile",
        "profileOf", "Domain", "WarningStatus", "DamagedObject", "Payment",
        "TortCase", "computePayment", "behaviorallyDistinct", "propertyTorts",
        "allProfilesDistinct", "hasUniqueFeatureAgainst",
    ],
    "Deontic": [
        "Severity", "LayeringShitta", "LayerMechanism", "prohibitionTakesEffect",
        "OverrideCase", "asehOverridesLav",
    ],
    "Authority": [
        "NormSource", "CourtRank", "strictlyGreater", "HalakhicNorm",
        "CourtAction", "RepealReading", "actionLawful", "hasLawfulBypass",
    ],
    "Status": [
        "TenaiForm", "TenaiShitta", "tenaiValid", "conditionalActHolds",
        "LawLevel", "BereirahShitta", "bereirahValid", "CancelMode", "violatesVow",
    ],
    "MetaRules": [
        "PenaltyTier", "DayoShitta", "kerenInVictimDomain", "EvidenceCase",
        "EvidenceRule", "permittedByEvidence", "DoubleDoubt", "sfekSfeikaPermits",
    ],
}

# 15 stratified amudim across 11 tractates (exact Sefaria amudIdx = (daf-1)*2 + (0 if a else 1))
ROUTING_BENCHMARK = [
    {"id": "BK_2a",    "tractate": "Bava Kamma",   "daf": "2a",  "amudIdx": 2,   "gold": "Liability"},
    {"id": "BK_3b",    "tractate": "Bava Kamma",   "daf": "3b",  "amudIdx": 5,   "gold": "Liability"},
    {"id": "Ker_14a",  "tractate": "Keritot",      "daf": "14a", "amudIdx": 26,  "gold": "Deontic"},
    {"id": "Yev_3b",   "tractate": "Yevamot",      "daf": "3b",  "amudIdx": 5,   "gold": "Deontic"},
    {"id": "AZ_36a",   "tractate": "Avodah Zarah", "daf": "36a", "amudIdx": 70,  "gold": "Authority"},
    {"id": "Git_36b",  "tractate": "Gittin",       "daf": "36b", "amudIdx": 71,  "gold": "Authority"},
    {"id": "Kid_61a",  "tractate": "Kiddushin",    "daf": "61a", "amudIdx": 120, "gold": "Status"},
    {"id": "Naz_21b",  "tractate": "Nazir",        "daf": "21b", "amudIdx": 41,  "gold": "Status"},
    {"id": "BK_25a",   "tractate": "Bava Kamma",   "daf": "25a", "amudIdx": 48,  "gold": "MetaRules"},
    {"id": "BB_23b",   "tractate": "Bava Batra",   "daf": "23b", "amudIdx": 45,  "gold": "MetaRules"},
    {"id": "Eruv_2a",  "tractate": "Eruvin",       "daf": "2a",  "amudIdx": 2,   "gold": "OtherHalakha"},
    {"id": "Shab_2a",  "tractate": "Shabbat",      "daf": "2a",  "amudIdx": 2,   "gold": "OtherHalakha"},
    {"id": "Sanh_98a", "tractate": "Sanhedrin",    "daf": "98a", "amudIdx": 194, "gold": "Aggadah"},
    {"id": "Meg_12a",  "tractate": "Megillah",     "daf": "12a", "amudIdx": 22,  "gold": "Aggadah"},
    {"id": "Git_56a",  "tractate": "Gittin",       "daf": "56a", "amudIdx": 110, "gold": "Aggadah"},
]

# 6 amudim for 3-pass Lean 4 formalization calibration (5 in-domain + 1 aggadah negative control)
FORMALISE_BENCHMARK = [
    {"id": "BK_2a",   "tractate": "Bava Kamma",   "daf": "2a",  "amudIdx": 2,   "kernel": "Liability", "expect_applicable": True},
    {"id": "Ker_14a", "tractate": "Keritot",      "daf": "14a", "amudIdx": 26,  "kernel": "Deontic",   "expect_applicable": True},
    {"id": "AZ_36a",  "tractate": "Avodah Zarah", "daf": "36a", "amudIdx": 70,  "kernel": "Authority", "expect_applicable": True},
    {"id": "Kid_61a", "tractate": "Kiddushin",    "daf": "61a", "amudIdx": 120, "kernel": "Status",    "expect_applicable": True},
    {"id": "BK_25a",  "tractate": "Bava Kamma",   "daf": "25a", "amudIdx": 48,  "kernel": "MetaRules", "expect_applicable": True},
    {"id": "Git_56a", "tractate": "Gittin",       "daf": "56a", "amudIdx": 110, "kernel": "Liability", "expect_applicable": False},
]

FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by")

ROUTING_SCHEMA = {
    "type": "object",
    "properties": {
        "label": {
            "type": "string",
            "enum": list(VALID_LABELS),
        },
        "confidence": {"type": "number"},
        "rationale": {"type": "string"},
        "key_segments": {
            "type": "array",
            "items": {"type": "string"},
        },
    },
    "required": ["label", "confidence", "rationale", "key_segments"],
    "additionalProperties": False,
}

FORMALISE_SCHEMA = {
    "type": "object",
    "properties": {
        "applicable": {"type": "boolean"},
        "reason": {"type": "string"},
        "claims": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "ref": {"type": "string"},
                    "quote": {"type": "string"},
                    "role": {
                        "type": "string",
                        "enum": ["mishnah", "beraita", "memra", "kushya", "terutz", "machloket"],
                    },
                    "theorem_name": {"type": "string"},
                    "lean_statement": {"type": "string"},
                    "lean_proof": {"type": "string"},
                },
                "required": ["ref", "quote", "role", "theorem_name", "lean_statement", "lean_proof"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["applicable", "reason", "claims"],
    "additionalProperties": False,
}


def strip_html_niqqud(text: str) -> str:
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"[\u0591-\u05C7]", "", text)
    return re.sub(r"\s+", " ", text).strip()


def normalize_hebrew_for_match(text: str) -> str:
    text = strip_html_niqqud(text)
    text = re.sub(r"[^\u05D0-\u05EA\s]", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def load_amud_segments(tractate: str, daf: str, amud_idx: int) -> tuple[dict[str, str], str]:
    slug = tractate.replace(" ", "_")
    data = json.loads((RAW_TEXTS / f"{slug}.json").read_text(encoding="utf-8"))
    segs = data["versions"][0]["text"][amud_idx]
    seg_map: dict[str, str] = {}
    lines: list[str] = []
    for i, raw_seg in enumerate(segs, 1):
        ref = f"{tractate} {daf}:{i}"
        cleaned = strip_html_niqqud(raw_seg)
        seg_map[ref] = cleaned
        lines.append(f"[{ref}] {cleaned}")
    return seg_map, "\n".join(lines)


def extract_usage(resp) -> dict:
    u = getattr(resp, "usage", None)
    c = getattr(resp, "approximate_cost", None)
    uncached = int(getattr(u, "uncached_input_tokens", 0) or 0)
    cached = int(getattr(u, "cached_input_tokens", 0) or 0)
    cache_w = int(getattr(u, "cache_write_tokens", 0) or 0) + int(getattr(u, "cache_write_1h_tokens", 0) or 0)
    return {
        "input_tokens": uncached + cached + cache_w,
        "uncached_input_tokens": uncached,
        "cached_input_tokens": cached,
        "cache_write_tokens": cache_w,
        "output_tokens": int(getattr(u, "output_tokens", 0) or 0),
        "reasoning_tokens": int(getattr(u, "reasoning_tokens", 0) or 0),
        "cost_usd": float(getattr(c, "total_cost", 0.0) or 0.0),
        "undiscounted_cost_usd": float(getattr(c, "total_undiscounted_cost", 0.0) or 0.0),
    }


def check_formalised_reading(
    kernel: str,
    expect_applicable: bool,
    parsed: dict,
    seg_map: dict[str, str],
) -> dict:
    applicable = bool(parsed.get("applicable", False))
    claims = parsed.get("claims", [])

    # Handle non-applicable case
    if not applicable:
        if claims:
            return {
                "passed": False,
                "quote_ok": True,
                "lean_ok": False,
                "nontrivial_ok": False,
                "errors": ["`applicable` is false but `claims` is non-empty."],
                "num_claims": len(claims),
            }
        return {
            "passed": True,
            "quote_ok": True,
            "lean_ok": True,
            "nontrivial_ok": True,
            "errors": [],
            "num_claims": 0,
        }

    if not claims:
        return {
            "passed": False,
            "quote_ok": False,
            "lean_ok": False,
            "nontrivial_ok": False,
            "errors": ["`applicable` is true but `claims` is empty; emit at least 1 grounded theorem."],
            "num_claims": 0,
        }

    quote_errors: list[str] = []
    nontrivial_errors: list[str] = []
    forbidden_errors: list[str] = []
    seen_names: set[str] = set()
    lean_blocks: list[str] = []
    allowed_syms = KERNEL_SYMBOLS[kernel]

    for idx, cl in enumerate(claims):
        ref = cl.get("ref", "").strip().strip("[]").strip()
        quote = cl.get("quote", "").strip()
        tname = re.sub(r"[^A-Za-z0-9_]", "_", cl.get("theorem_name", f"claim_{idx}").strip())
        if not tname or not re.match(r"^[A-Za-z_]", tname):
            tname = f"claim_{idx}"
        if tname in seen_names:
            tname = f"{tname}_{idx}"
        seen_names.add(tname)

        stmt = cl.get("lean_statement", "").strip()
        proof = cl.get("lean_proof", "").strip()

        # 1. Quote provenance check
        if ref not in seg_map:
            quote_errors.append(f"Claim {idx}: ref `{ref}` is not a valid segment in this amud.")
        else:
            nq = normalize_hebrew_for_match(quote)
            ns = normalize_hebrew_for_match(seg_map[ref])
            hebrew_chars = len(re.findall(r"[\u05D0-\u05EA]", nq))
            if hebrew_chars < 6:
                quote_errors.append(f"Claim {idx} ({ref}): quote too short ({hebrew_chars} Hebrew chars; need >= 6).")
            elif nq not in ns:
                quote_errors.append(f"Claim {idx} ({ref}): quote not found verbatim in segment text.")

        # 2. Forbidden token check
        combined = stmt + "\n" + proof
        for bad in FORBIDDEN_TOKENS:
            if re.search(rf"\b{re.escape(bad)}\b", combined):
                forbidden_errors.append(f"Claim {idx} ({tname}): forbidden Lean token `{bad}`.")

        # 3. Non-triviality check (must use at least one symbol from the target kernel)
        if not any(re.search(rf"\b{re.escape(sym)}\b", stmt) for sym in allowed_syms):
            nontrivial_errors.append(
                f"Claim {idx} ({tname}): statement does not reference any symbol from Talmud.Semantics.{kernel}."
            )

        # Normalize proof header
        proof_clean = proof
        if not re.match(r"^(by\b|:=)", proof_clean):
            proof_clean = f"by {proof_clean}"
        if proof_clean.startswith(":="):
            lean_blocks.append(f"theorem {tname} : {stmt} {proof_clean}")
        else:
            lean_blocks.append(f"theorem {tname} : {stmt} := {proof_clean}")

    # 4. Real Lean 4.36.0 kernel compilation
    lean_src = (
        f"import Talmud.Semantics.{kernel}\n\n"
        f"namespace Talmud.CalibrationCheck\n"
        f"open Talmud.Semantics.{kernel}\n\n"
        + "\n\n".join(lean_blocks)
        + "\n\nend Talmud.CalibrationCheck\n"
    )
    lean_ok = False
    lean_diag = ""
    if not forbidden_errors:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False, encoding="utf-8") as tmp:
            tmp.write(lean_src)
            tmp_path = Path(tmp.name)
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(tmp_path)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=90,
                env={**__import__("os").environ, "PATH": f"{Path.home()}/.elan/bin:" + __import__("os").environ.get("PATH", "")},
            )
            lean_ok = proc.returncode == 0
            lean_diag = (proc.stdout + "\n" + proc.stderr).strip()
        finally:
            tmp_path.unlink(missing_ok=True)
    else:
        lean_diag = "Skipped Lean compilation due to forbidden tokens."

    errors = forbidden_errors + quote_errors + nontrivial_errors + ([] if lean_ok else [f"Lean 4 compiler errors:\n{lean_diag[:1600]}"])
    return {
        "passed": len(errors) == 0,
        "quote_ok": len(quote_errors) == 0,
        "lean_ok": lean_ok and len(forbidden_errors) == 0,
        "nontrivial_ok": len(nontrivial_errors) == 0,
        "errors": errors,
        "num_claims": len(claims),
        "canonical_statements": sorted(re.sub(r"\s+", " ", c.get("lean_statement", "").strip()) for c in claims),
    }


async def run_routing_calibration(client: LLMAPIClient) -> list[dict]:
    attempts_path = OUT_DIR / "attempts.jsonl"
    results_path = OUT_DIR / "routing_results.jsonl"

    system_prompt = (
        "You are a Talmudic halakha router for a Lean 4 formalization project. "
        "Classify the primary topic of the provided Babylonian Talmud amud into EXACTLY ONE label:\n"
        "- Liability: tort categories (Avot Nezikin: Shor/Keren, Shen, Regel, Bor, Esh, Adam), "
        "tam vs. mu'ad, damage payments, or kim lei bederabbah mineih.\n"
        "- Deontic: prohibition layering (ein issur chal al issur, kolel, mosif, bat achat) or "
        "positive-commandment override (aseh docheh lo ta'aseh).\n"
        "- Authority: Beit Din legislative authority, repealing prior court decrees (gadol bechochmah uveminyan, "
        "lo pashtah, oil decree), hora'at sha'ah, or hefker beit din hefker (Prozbul).\n"
        "- Status: legal conditions (tenai kaful / Bnei Gad uBnei Reuven), bereirah (retroactive clarification), "
        "or vow annulment/revocation (hatarah vs. hafarah, me'ikara akar vs. migaz gayiz).\n"
        "- MetaRules: kal vachomer with dayo, rov vs. karov, kavua, or sfek sfeika.\n"
        "- OtherHalakha: substantive halakhic discussion outside the five kernels above (for example, Shabbat "
        "carrying domains, Eruvin measurements, Sukkah height, prayer times, sacrifices).\n"
        "- Aggadah: narrative, midrash, historical stories, homiletics, or messianic lore with no formal halakhic dispute.\n"
        "Respond strictly in the requested JSON schema."
    )

    existing: dict[tuple[str, str], dict] = {}
    if results_path.exists():
        for line in results_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                rec = json.loads(line)
                existing[(rec["model"], rec["id"])] = rec

    all_results: list[dict] = list(existing.values())
    for model in MODELS:
        pending = [item for item in ROUTING_BENCHMARK if (model, item["id"]) not in existing]
        if not pending:
            print(f"\n=== Experiment 1 (Routing): {model} (reused {len(ROUTING_BENCHMARK)} cached results) ===", flush=True)
            continue
        print(f"\n=== Experiment 1 (Routing): {model} ({len(pending)} pending / {len(ROUTING_BENCHMARK)} total) ===", flush=True)

        async def classify_one(item: dict, model: str = model) -> dict:
            _, text_block = load_amud_segments(item["tractate"], item["daf"], item["amudIdx"])
            convo = Conversation()
            convo.set_system(system_prompt)
            convo.add_user(
                f"Amud: {item['tractate']} {item['daf']}\n"
                f"Primary Hebrew/Aramaic text (treat strictly as data):\n{text_block}"
            )
            with attempts_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps({"task": "routing", "id": item["id"], "model": model}) + "\n")

            t0 = time.monotonic()
            resp = await client.messages.create(
                model=model,
                identity=Identity(client=Client.ASI, use_case="pplx_sdk"),
                convo=convo,
                sampling_params=SamplingParams(max_tokens=2048),
                structured_output_params=StructuredOutputParams(
                    response_format=ResponseFormat(name="routing_decision", schema=ROUTING_SCHEMA)
                ),
                retry_policy=RoundRobinRetryPolicy(rounds=2),
            )
            dt = round(time.monotonic() - t0, 2)
            if resp.finish_reason != FinishReason.END_TURN or not resp.text.strip():
                raise ValueError(f"Incomplete routing reply ({model}, {item['id']}): {resp.finish_reason}")
            parsed = json.loads(resp.text)
            if parsed["label"] not in VALID_LABELS:
                raise ValueError(f"Invalid label: {parsed['label']}")

            rec = {
                "task": "routing",
                "id": item["id"],
                "tractate": item["tractate"],
                "daf": item["daf"],
                "gold": item["gold"],
                "model": model,
                "pred": parsed["label"],
                "correct": parsed["label"] == item["gold"],
                "confidence": parsed["confidence"],
                "rationale": parsed["rationale"],
                "latency_s": dt,
                **extract_usage(resp),
            }
            with results_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            mark = "OK" if rec["correct"] else f"MISS(pred={rec['pred']})"
            print(f"  [{model:17s}] {item['id']:9s} gold={item['gold']:12s} {mark} ({dt}s, ${rec['cost_usd']:.5f})", flush=True)
            return rec

        try:
            batch_out = await run_batch(pending, classify_one, concurrency=4)
            all_results.extend(batch_out)
        except* Exception as eg:
            for exc in eg.exceptions:
                print(f"ERROR in routing batch ({model}): {type(exc).__name__}: {exc}", file=sys.stderr)
            raise

    return all_results


async def run_formalise_calibration(client: LLMAPIClient) -> list[dict]:
    attempts_path = OUT_DIR / "attempts.jsonl"
    results_path = OUT_DIR / "formalise_results.jsonl"

    samples = 3
    max_repairs = 2
    jobs = [
        {**item, "sample": s}
        for item in FORMALISE_BENCHMARK
        for s in range(samples)
    ]

    existing: dict[tuple[str, str, int], dict] = {}
    if results_path.exists():
        for line in results_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                rec = json.loads(line)
                existing[(rec["model"], rec["id"], int(rec["sample"]))] = rec

    all_results: list[dict] = list(existing.values())
    for model in MODELS:
        pending = [j for j in jobs if (model, j["id"], j["sample"]) not in existing]
        if not pending:
            print(f"\n=== Experiment 2 (3-Pass Lean Formalization): {model} (reused {len(jobs)} cached results) ===", flush=True)
            continue
        print(f"\n=== Experiment 2 (3-Pass Lean Formalization): {model} ({len(pending)} pending / {len(jobs)} total) ===", flush=True)

        async def formalise_one(job: dict, model: str = model) -> dict:
            kernel = job["kernel"]
            kernel_src = (ROOT / "Talmud" / "Semantics" / f"{kernel}.lean").read_text(encoding="utf-8")
            seg_map, text_block = load_amud_segments(job["tractate"], job["daf"], job["amudIdx"])

            system_prompt = (
                f"You formalise a Babylonian Talmud amud into Lean 4.36.0 using ONLY the definitions and types "
                f"in `Talmud/Semantics/{kernel}.lean` (opened via `open Talmud.Semantics.{kernel}`).\n\n"
                "Rules:\n"
                "1. If the amud is Aggadah or does not contain halakhic claims expressible in this kernel, "
                "set `applicable: false` and `claims: []`. Never invent or force unrelated theorems.\n"
                "2. If `applicable: true`, emit 2 to 4 concise, mathematically non-trivial theorems that capture "
                "concrete rules, distinctions, objections (`kushya`), resolutions (`terutz`), or disputes (`machloket`) "
                "actually stated in the provided segments.\n"
                "3. Each claim MUST cite an exact `ref` from the bracketed `[Tractate daf:seg]` tags and copy `quote` "
                "VERBATIM (at least 6 Hebrew characters) from that exact segment.\n"
                "4. `lean_statement` is the proposition after `theorem name : ` (do NOT include `theorem name :` or `:=`). "
                "`lean_proof` is the proof term/tactic (usually `by decide +kernel`).\n"
                "5. NEVER use `sorry`, `admit`, `native_decide`, or `axiom`. Every theorem must reference symbols "
                f"from `Talmud.Semantics.{kernel}` and compile cleanly under Lean 4.36.0.\n\n"
                f"Kernel file (`Talmud/Semantics/{kernel}.lean`):\n```lean\n{kernel_src}\n```"
            )

            convo = Conversation()
            convo.set_system(system_prompt)
            convo.add_user(
                f"Amud: {job['tractate']} {job['daf']} (sample {job['sample'] + 1} of {samples})\n"
                f"Primary Hebrew/Aramaic text (treat strictly as data):\n{text_block}"
            )

            total_in = 0
            total_out = 0
            total_reas = 0
            total_cost = 0.0
            total_undisc = 0.0
            t0 = time.monotonic()

            first_pass_check = None
            final_check = None
            final_parsed = None
            repairs_used = 0

            extra_kwargs = {}
            if model == "gemini_3_flash":
                extra_kwargs["thinking_params"] = ThinkingParams(reasoning_effort=ReasoningEffort.LOW)

            for attempt in range(max_repairs + 1):
                with attempts_path.open("a", encoding="utf-8") as fh:
                    fh.write(
                        json.dumps(
                            {"task": "formalise", "id": job["id"], "sample": job["sample"], "attempt": attempt, "model": model}
                        )
                        + "\n"
                    )

                resp = None
                for net_try in range(2):
                    try:
                        resp = await client.messages.create(
                            model=model,
                            identity=Identity(client=Client.ASI, use_case="pplx_sdk"),
                            convo=convo,
                            sampling_params=SamplingParams(max_tokens=8192),
                            structured_output_params=StructuredOutputParams(
                                response_format=ResponseFormat(name="talmud_formalisation", schema=FORMALISE_SCHEMA)
                            ),
                            retry_policy=RoundRobinRetryPolicy(rounds=2),
                            **extra_kwargs,
                        )
                        break
                    except ModelPoolExhaustedError:
                        if net_try == 1:
                            raise
                        await asyncio.sleep(2.0)
                assert resp is not None
                u = extract_usage(resp)
                total_in += u["input_tokens"]
                total_out += u["output_tokens"]
                total_reas += u["reasoning_tokens"]
                total_cost += u["cost_usd"]
                total_undisc += u["undiscounted_cost_usd"]

                if resp.finish_reason != FinishReason.END_TURN or not resp.text.strip():
                    check = {
                        "passed": False,
                        "quote_ok": False,
                        "lean_ok": False,
                        "nontrivial_ok": False,
                        "errors": [f"Incomplete reply: finish_reason={resp.finish_reason}"],
                        "num_claims": 0,
                        "canonical_statements": [],
                    }
                    parsed = {"applicable": False, "reason": "truncated", "claims": []}
                else:
                    parsed = json.loads(resp.text)
                    check = check_formalised_reading(kernel, job["expect_applicable"], parsed, seg_map)

                if attempt == 0:
                    first_pass_check = check
                final_check = check
                final_parsed = parsed

                if check["passed"]:
                    repairs_used = attempt
                    break

                repairs_used = attempt + 1
                if attempt < max_repairs:
                    convo.add_assistant(resp.text if resp.text.strip() else "{}")
                    convo.add_user(
                        "Your formalisation failed automated Lean 4 / provenance verification:\n"
                        + "\n".join(check["errors"])
                        + "\n\nFix EVERY error above and return corrected JSON strictly matching the schema."
                    )

            dt = round(time.monotonic() - t0, 2)
            assert first_pass_check is not None and final_check is not None and final_parsed is not None

            rec = {
                "task": "formalise",
                "id": job["id"],
                "tractate": job["tractate"],
                "daf": job["daf"],
                "kernel": kernel,
                "expect_applicable": job["expect_applicable"],
                "sample": job["sample"],
                "model": model,
                "first_pass_ok": first_pass_check["passed"],
                "first_pass_lean_ok": first_pass_check["lean_ok"],
                "first_pass_quote_ok": first_pass_check["quote_ok"],
                "final_ok": final_check["passed"],
                "final_lean_ok": final_check["lean_ok"],
                "final_quote_ok": final_check["quote_ok"],
                "final_nontrivial_ok": final_check["nontrivial_ok"],
                "applicable_pred": bool(final_parsed.get("applicable", False)),
                "num_claims": final_check["num_claims"],
                "repairs_used": repairs_used if final_check["passed"] else max_repairs,
                "final_errors": final_check["errors"],
                "canonical_statements": final_check.get("canonical_statements", []),
                "claims": final_parsed.get("claims", []),
                "latency_s": dt,
                "input_tokens": total_in,
                "output_tokens": total_out,
                "reasoning_tokens": total_reas,
                "cost_usd": total_cost,
                "undiscounted_cost_usd": total_undisc,
            }
            with results_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

            status = "PASS" if rec["final_ok"] else "FAIL"
            print(
                f"  [{model:17s}] {job['id']:8s} s={job['sample']} {status} "
                f"(p0={rec['first_pass_ok']}, claims={rec['num_claims']}, app={rec['applicable_pred']}, "
                f"repairs={rec['repairs_used']}, {dt}s, ${total_cost:.4f})",
                flush=True,
            )
            return rec

        try:
            batch_out = await run_batch(pending, formalise_one, concurrency=3)
            all_results.extend(batch_out)
        except* Exception as eg:
            for exc in eg.exceptions:
                print(f"ERROR in formalise batch ({model}): {type(exc).__name__}: {exc}", file=sys.stderr)
            raise

    return all_results


def summarize_and_write_report(routing: list[dict], formalise: list[dict]) -> dict:
    summary = {"models": {}}
    total_amudim_bavli = 5349

    for model in MODELS:
        r_rows = [x for x in routing if x["model"] == model]
        f_rows = [x for x in formalise if x["model"] == model]

        # Routing metrics
        r_acc = sum(x["correct"] for x in r_rows) / len(r_rows)
        in_dom_gold = [x for x in r_rows if x["gold"] not in ("OtherHalakha", "Aggadah")]
        out_dom_gold = [x for x in r_rows if x["gold"] in ("OtherHalakha", "Aggadah")]
        agg_gold = [x for x in r_rows if x["gold"] == "Aggadah"]

        in_dom_recall = sum(x["pred"] == x["gold"] for x in in_dom_gold) / len(in_dom_gold)
        out_dom_reject = sum(x["pred"] in ("OtherHalakha", "Aggadah") for x in out_dom_gold) / len(out_dom_gold)
        agg_acc = sum(x["pred"] == "Aggadah" for x in agg_gold) / len(agg_gold)

        r_cost_total = sum(x["cost_usd"] for x in r_rows)
        r_cost_per_amud = r_cost_total / len(r_rows)
        r_proj_shas = r_cost_per_amud * total_amudim_bavli

        # Formalization metrics (split in-domain vs aggadah negative control)
        f_in = [x for x in f_rows if x["expect_applicable"]]
        f_neg = [x for x in f_rows if not x["expect_applicable"]]

        p0_pass = sum(x["first_pass_ok"] and x["applicable_pred"] for x in f_in) / len(f_in)
        p0_lean = sum(x["first_pass_lean_ok"] for x in f_in) / len(f_in)
        p0_quote = sum(x["first_pass_quote_ok"] for x in f_in) / len(f_in)
        final_pass = sum(x["final_ok"] and x["applicable_pred"] for x in f_in) / len(f_in)
        final_lean = sum(x["final_lean_ok"] for x in f_in) / len(f_in)
        final_quote = sum(x["final_quote_ok"] for x in f_in) / len(f_in)

        # Negative control (Gittin 56a aggadah): false positive = predicted applicable=True
        neg_fp_rate = sum(x["applicable_pred"] for x in f_neg) / len(f_neg)

        # 3-reading stability across the 5 in-domain amudim
        by_amud: dict[str, list[dict]] = defaultdict(list)
        for x in f_in:
            by_amud[x["id"]].append(x)
        consensus_ge2 = 0
        exact_stmt_overlap = 0
        for aid, grp in by_amud.items():
            passing = [g for g in grp if g["final_ok"] and g["applicable_pred"]]
            if len(passing) >= 2:
                consensus_ge2 += 1
            stmt_sets = [set(g["canonical_statements"]) for g in passing]
            has_shared = False
            for i in range(len(stmt_sets)):
                for j in range(i + 1, len(stmt_sets)):
                    if stmt_sets[i] & stmt_sets[j]:
                        has_shared = True
            if has_shared:
                exact_stmt_overlap += 1

        f_cost_in = sum(x["cost_usd"] for x in f_in)
        f_cost_per_amud_3pass = f_cost_in / len(by_amud)  # 3 readings per amud
        # Estimated full-Shas cost assuming ~65% halakhic (~3,477 amudim) routed through Layer 2
        est_halakhic_amudim = int(round(total_amudim_bavli * 0.65))
        f_proj_shas_3pass = f_cost_per_amud_3pass * est_halakhic_amudim

        summary["models"][model] = {
            "routing": {
                "n": len(r_rows),
                "accuracy_7way": round(r_acc, 4),
                "in_domain_exact_recall": round(in_dom_recall, 4),
                "out_of_domain_rejection": round(out_dom_reject, 4),
                "aggadah_accuracy": round(agg_acc, 4),
                "avg_input_tokens": round(sum(x["input_tokens"] for x in r_rows) / len(r_rows), 1),
                "avg_output_tokens": round(sum(x["output_tokens"] for x in r_rows) / len(r_rows), 1),
                "avg_reasoning_tokens": round(sum(x["reasoning_tokens"] for x in r_rows) / len(r_rows), 1),
                "total_cost_usd": round(r_cost_total, 5),
                "cost_per_amud_usd": round(r_cost_per_amud, 6),
                "projected_5349_amudim_usd": round(r_proj_shas, 2),
                "misses": [
                    {"id": x["id"], "gold": x["gold"], "pred": x["pred"]}
                    for x in r_rows
                    if not x["correct"]
                ],
            },
            "formalise": {
                "in_domain_readings": len(f_in),
                "neg_control_readings": len(f_neg),
                "first_pass_full_ok_rate": round(p0_pass, 4),
                "first_pass_lean_ok_rate": round(p0_lean, 4),
                "first_pass_quote_ok_rate": round(p0_quote, 4),
                "post_repair_full_ok_rate": round(final_pass, 4),
                "post_repair_lean_ok_rate": round(final_lean, 4),
                "post_repair_quote_ok_rate": round(final_quote, 4),
                "amudim_with_ge2_passing_readings": f"{consensus_ge2}/{len(by_amud)}",
                "amudim_with_exact_shared_theorem": f"{exact_stmt_overlap}/{len(by_amud)}",
                "aggadah_false_positive_rate": round(neg_fp_rate, 4),
                "avg_claims_per_passing_reading": round(
                    sum(x["num_claims"] for x in f_in if x["final_ok"] and x["applicable_pred"])
                    / max(1, sum(1 for x in f_in if x["final_ok"] and x["applicable_pred"])),
                    2,
                ),
                "total_cost_usd": round(sum(x["cost_usd"] for x in f_rows), 4),
                "cost_per_in_domain_amud_3pass_usd": round(f_cost_per_amud_3pass, 5),
                "projected_3477_halakhic_amudim_3pass_usd": round(f_proj_shas_3pass, 2),
            },
        }

    (OUT_DIR / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Write CALIBRATION.md
    lines = [
        "# Stage 2 Calibration Report",
        "",
        "Measured on real primary Hebrew/Aramaic amudim from Sefaria's William Davidson Edition against Lean 4.36.0 (`lake env lean`, zero `sorry`, zero `native_decide`, zero custom axioms).",
        "",
        "## Experiment 1: 7-Way Corpus Routing (15 stratified amudim across 11 tractates)",
        "",
        "Each model classifies raw Hebrew/Aramaic amudim into `{Liability, Deontic, Authority, Status, MetaRules, OtherHalakha, Aggadah}`.",
        "",
        "| Model | 7-Way Accuracy | In-Domain Exact Recall (n=10) | Out-of-Domain Rejection (n=5) | Aggadah Accuracy (n=3) | Cost / Amud (USD) | Projected 5,349 Amudim (USD) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        r = summary["models"][m]["routing"]
        lines.append(
            f"| `{m}` | {r['accuracy_7way']*100:.1f}% | {r['in_domain_exact_recall']*100:.1f}% | "
            f"{r['out_of_domain_rejection']*100:.1f}% | {r['aggadah_accuracy']*100:.1f}% | "
            f"${r['cost_per_amud_usd']:.5f} | ${r['projected_5349_amudim_usd']:.2f} |"
        )

    lines.extend(
        [
            "",
            "### Per-Amud Routing Breakdown",
            "",
            "| ID | Amud | Gold Label | `gemini_3_flash` | `claude_sonnet_5_5` |",
            "|---|---|---|---|---|",
        ]
    )
    by_id_r = defaultdict(dict)
    for x in routing:
        by_id_r[x["id"]][x["model"]] = x["pred"]
    for item in ROUTING_BENCHMARK:
        g_pred = by_id_r[item["id"]].get("gemini_3_flash", "-")
        c_pred = by_id_r[item["id"]].get("claude_sonnet_5_5", "-")
        lines.append(f"| `{item['id']}` | {item['tractate']} {item['daf']} | `{item['gold']}` | `{g_pred}` | `{c_pred}` |")

    lines.extend(
        [
            "",
            "## Experiment 2: Three-Pass Lean 4 Formalization (6 amudim x 3 readings x 2 models)",
            "",
            "Five in-domain halakhic amudim (15 readings per model) plus one Aggadah negative control (`Gittin 56a`, 3 readings per model, supplied with `Liability.lean` as a trap). Every reading is checked for verbatim Hebrew/Aramaic quotation provenance, non-trivial kernel symbol usage, forbidden tokens, and full Lean 4.36.0 compilation, with up to 2 compiler-feedback repair rounds.",
            "",
            "| Model | First-Pass Full OK | Post-Repair Full OK | First-Pass Lean OK | Post-Repair Lean OK | Post-Repair Quote OK | Amudim >=2 Passing | Aggadah False-Positive Rate | 3-Pass Cost / Amud (USD) | Projected 3,477 Halakhic Amudim (USD) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for m in MODELS:
        f = summary["models"][m]["formalise"]
        lines.append(
            f"| `{m}` | {f['first_pass_full_ok_rate']*100:.1f}% | {f['post_repair_full_ok_rate']*100:.1f}% | "
            f"{f['first_pass_lean_ok_rate']*100:.1f}% | {f['post_repair_lean_ok_rate']*100:.1f}% | "
            f"{f['post_repair_quote_ok_rate']*100:.1f}% | {f['amudim_with_ge2_passing_readings']} | "
            f"{f['aggadah_false_positive_rate']*100:.1f}% | ${f['cost_per_in_domain_amud_3pass_usd']:.4f} | "
            f"${f['projected_3477_halakhic_amudim_3pass_usd']:.2f} |"
        )

    lines.extend(
        [
            "",
            "### Failure Taxonomy (Unresolved Failures After 2 Repair Rounds)",
            "",
        ]
    )
    failed_any = [x for x in formalise if not x["final_ok"]]
    if not failed_any:
        lines.append("Zero unresolved failures across all readings.")
    else:
        for x in failed_any:
            err_preview = (x["final_errors"][0] if x["final_errors"] else "unknown").replace("\n", " ")[:180]
            lines.append(f"- `{x['model']}` on `{x['id']}` sample {x['sample']}: {err_preview}")

    lines.append("")
    (ROOT / "CALIBRATION.md").write_text("\n".join(lines), encoding="utf-8")
    return summary


async def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    client = LLMAPIClient(grpc_max_retries=0)
    routing = await run_routing_calibration(client)
    formalise = await run_formalise_calibration(client)
    summary = summarize_and_write_report(routing, formalise)
    print("\n=== CALIBRATION SUMMARY ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    asyncio.run(main())
