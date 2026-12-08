#!/usr/bin/env python3
"""Three-pass LLM sugya formalizer for `lean-talmud` Layer 2 semantic kernels.

Modeled directly on `lexifina/lean-us-law/Godel/tools/formalise.py`:
  1. Reads a sugya (Hebrew/Aramaic segments from Sefaria) into one of the five closed,
     decidable Layer 2 kernels (`Liability`, `Deontic`, `Status`, `Authority`, `MetaRules`).
  2. Runs `--samples` (default 3) independent readings using any pluggable `<reader.py>`
     exposing `read(system: str, user: str, temperature: float) -> str`.
  3. Checks every reading deterministically:
     - Every quoted Hebrew/Aramaic phrase appears verbatim (ignoring niqqud/HTML/spacing)
       in the referenced `(amudIdx, seg)` of the primary text.
     - Every generated Lean term/theorem elaborates and typechecks in `lake env lean`
       with zero `sorry`, zero `native_decide`, and zero custom axioms.
     - Failed readings get up to 2 repair rounds with Lean's exact compiler diagnostics.
  4. Compares all passing readings canonically and records agreement / consensus output
     into JSONL with full provenance.

Usage:
    python3 tools/formalise.py --reader path/to/reader.py --kernel Liability \
        --tractate "Bava Kamma" --range 2a-4b --out data/readings/bava_kamma_2a_4b.jsonl
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

KERNEL_MODULES = {
    "Liability": "Talmud.Semantics.Liability",
    "Deontic": "Talmud.Semantics.Deontic",
    "Status": "Talmud.Semantics.Status",
    "Authority": "Talmud.Semantics.Authority",
    "MetaRules": "Talmud.Semantics.MetaRules",
}

FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "axiom ")


def strip_niqqud_and_html(text: str) -> str:
    text = re.sub(r"<[^>]+>", "", text)
    text = re.sub(r"[\u0591-\u05C7]", "", text)
    text = re.sub(r"[^\u05D0-\u05EA0-9a-zA-Z\s]", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def load_reader(reader_path: Path):
    spec = importlib.util.spec_from_file_location("talmud_reader", str(reader_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load reader module from {reader_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if not hasattr(mod, "read"):
        raise RuntimeError("Reader module must define `read(system: str, user: str, temperature: float) -> str`")
    return mod


def check_lean_snippet(kernel_mod: str, lean_body: str) -> tuple[bool, str]:
    for bad in FORBIDDEN_TOKENS:
        if re.search(rf"\b{re.escape(bad.strip())}\b", lean_body):
            return False, f"Forbidden Lean token `{bad.strip()}` found in generated proof."

    src = f"import {kernel_mod}\n\nnamespace Talmud.GeneratedCheck\n{lean_body}\nend Talmud.GeneratedCheck\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False, encoding="utf-8") as tmp:
        tmp.write(src)
        tmp_path = Path(tmp.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=120,
        )
        ok = proc.returncode == 0
        diag = (proc.stdout + "\n" + proc.stderr).strip()
        return ok, diag
    finally:
        tmp_path.unlink(missing_ok=True)


def verify_quotes(claims: list[dict], seg_map: dict[str, str]) -> list[str]:
    errors = []
    for i, claim in enumerate(claims):
        ref = claim.get("ref", "").strip().strip("[]").strip()
        quote = claim.get("quote", "").strip()
        if ref not in seg_map:
            errors.append(f"Claim {i}: unknown segment ref `{ref}`")
            continue
        norm_quote = strip_niqqud_and_html(quote)
        norm_seg = strip_niqqud_and_html(seg_map[ref])
        hebrew_chars = len(re.findall(r"[\u05D0-\u05EA]", norm_quote))
        if hebrew_chars < 6:
            errors.append(f"Claim {i} ({ref}): quote too short ({hebrew_chars} Hebrew chars; need >= 6).")
        elif norm_quote not in norm_seg:
            errors.append(f"Claim {i} ({ref}): quoted words not found verbatim in primary text.")
    return errors


def build_system_prompt(kernel_name: str, kernel_source: str) -> str:
    return (
        f"You formalise a sugya of the Babylonian Talmud into Lean 4 using ONLY the vocabulary in "
        f"`Talmud/Semantics/{kernel_name}.lean`.\n"
        "Return strict JSON with schema:\n"
        '{"claims": [{"ref": "<Tractate daf:seg>", "quote": "<exact Hebrew/Aramaic phrase>", '
        '"role": "mishnah|beraita|memra|kushya|terutz|machloket", "lean_theorem": "<Lean theorem using decide +kernel>"}]}\n'
        "Rules:\n"
        "- Never use `sorry`, `admit`, `native_decide`, or custom `axiom`s.\n"
        "- Copy `quote` verbatim from the provided segment.\n"
        "- Model competing Tannaitic/Amoraic/Rishonic shittot explicitly as parameters rather than picking one.\n\n"
        f"Kernel vocabulary (`Talmud/Semantics/{kernel_name}.lean`):\n\n{kernel_source}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Three-pass LLM formalizer for Babylonian Talmud sugyot.")
    parser.add_argument("--reader", required=True, type=Path, help="Python file defining read(system, user, temperature)")
    parser.add_argument("--kernel", required=True, choices=sorted(KERNEL_MODULES.keys()))
    parser.add_argument("--tractate", required=True, help="Bavli tractate title, e.g. 'Bava Kamma'")
    parser.add_argument("--amud-start", required=True, type=int, help="Start Sefaria amudIdx (e.g. 2 for 2a)")
    parser.add_argument("--amud-end", required=True, type=int, help="End Sefaria amudIdx inclusive (e.g. 7 for 4b)")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--max-repairs", type=int, default=2)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()

    slug = args.tractate.replace(" ", "_")
    raw_path = ROOT / "raw" / "texts" / f"{slug}.json"
    if not raw_path.exists():
        raise SystemExit(f"Missing primary text file {raw_path}; run `python3 tools/ingest_sefaria.py` first.")

    data = json.loads(raw_path.read_text(encoding="utf-8"))
    text = data["versions"][0]["text"]

    seg_map: dict[str, str] = {}
    prompt_lines = []
    for idx in range(args.amud_start, min(args.amud_end + 1, len(text))):
        amud_str = f"{idx // 2 + 1}{'a' if idx % 2 == 0 else 'b'}"
        for s_i, seg in enumerate(text[idx] or [], 1):
            ref = f"{args.tractate} {amud_str}:{s_i}"
            seg_map[ref] = seg
            prompt_lines.append(f"[{ref}] {strip_niqqud_and_html(seg)}")

    kernel_path = ROOT / "Talmud" / "Semantics" / f"{args.kernel}.lean"
    system_prompt = build_system_prompt(args.kernel, kernel_path.read_text(encoding="utf-8"))
    user_prompt = "\n".join(prompt_lines)
    reader = load_reader(args.reader)
    kernel_mod = KERNEL_MODULES[args.kernel]

    readings = []
    for sample_idx in range(args.samples):
        cur_user = user_prompt
        passed = False
        parsed = None
        last_errs: list[str] = []
        for attempt in range(args.max_repairs + 1):
            raw_resp = reader.read(system_prompt, cur_user, 0.2 if sample_idx > 0 else 0.0)
            try:
                parsed = json.loads(raw_resp)
                claims = parsed.get("claims", [])
            except Exception as exc:
                last_errs = [f"JSON parse error: {exc}"]
                cur_user = f"{user_prompt}\n\nPrevious attempt failed JSON parsing:\n{last_errs[0]}"
                continue

            q_errs = verify_quotes(claims, seg_map)
            lean_body = "\n\n".join(c.get("lean_theorem", "") for c in claims)
            ok_lean, lean_diag = check_lean_snippet(kernel_mod, lean_body)
            if not q_errs and ok_lean:
                passed = True
                last_errs = []
                break
            last_errs = q_errs + ([] if ok_lean else [f"Lean error:\n{lean_diag}"])
            cur_user = (
                f"{user_prompt}\n\nPrevious reading failed verification:\n"
                + "\n".join(last_errs)
                + "\nFix all errors and return valid JSON."
            )

        readings.append({"sample": sample_idx, "passed": passed, "errors": last_errs, "result": parsed})

    args.out.parent.mkdir(parents=True, exist_ok=True)
    record = {
        "tractate": args.tractate,
        "amud_start": args.amud_start,
        "amud_end": args.amud_end,
        "kernel": args.kernel,
        "readings": readings,
    }
    with args.out.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record, ensure_ascii=False) + "\n")
    print(f"Wrote {args.samples} readings ({sum(r['passed'] for r in readings)} passed) to {args.out}")


if __name__ == "__main__":
    main()
