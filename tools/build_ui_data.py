#!/usr/bin/env python3
"""
Build /home/user/workspace/lean-talmud-ui/data.js from the verified 14-kernel
whole-Shas Lean 4 corpus and Layer 2 consensus outputs.
"""
from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path("/home/user/workspace/lean-talmud")
UI_DATA_PATH = Path("/home/user/workspace/lean-talmud-ui/data.js")
LAYER2 = ROOT / "data" / "layer2"

ALL_14_KERNELS = [
    "Liability",
    "Deontic",
    "Authority",
    "Status",
    "MetaRules",
    "Mitzvot",
    "Shabbat",
    "Kashrut",
    "BerachotAndTefillah",
    "Moed",
    "FamilyStatus",
    "CivilLaw",
    "TempleAndPurity",
    "EthicsAndNoahide",
]

# Canonical 63 Mishnah tractates (order, title, hebrew, seder, mishnah_ctor)
SHAS_63 = [
    (1, "Berakhot", "ברכות", "Zeraim", "berakhot"),
    (2, "Peah", "פאה", "Zeraim", "peah"),
    (3, "Demai", "דמאי", "Zeraim", "demai"),
    (4, "Kilayim", "כלאיים", "Zeraim", "kilayim"),
    (5, "Sheviit", "שביעית", "Zeraim", "sheviit"),
    (6, "Terumot", "תרומות", "Zeraim", "terumot"),
    (7, "Maasrot", "מעשרות", "Zeraim", "maasrot"),
    (8, "Maaser Sheni", "מעשר שני", "Zeraim", "maaserSheni"),
    (9, "Challah", "חלה", "Zeraim", "challah"),
    (10, "Orlah", "ערלה", "Zeraim", "orlah"),
    (11, "Bikkurim", "ביכורים", "Zeraim", "bikkurim"),
    (12, "Shabbat", "שבת", "Moed", "shabbat"),
    (13, "Eruvin", "עירובין", "Moed", "eruvin"),
    (14, "Pesachim", "פסחים", "Moed", "pesachim"),
    (15, "Shekalim", "שקלים", "Moed", "shekalim"),
    (16, "Yoma", "יומא", "Moed", "yoma"),
    (17, "Sukkah", "סוכה", "Moed", "sukkah"),
    (18, "Beitzah", "ביצה", "Moed", "beitzah"),
    (19, "Rosh Hashanah", "ראש השנה", "Moed", "roshHashanah"),
    (20, "Taanit", "תענית", "Moed", "taanit"),
    (21, "Megillah", "מגילה", "Moed", "megillah"),
    (22, "Moed Katan", "מועד קטן", "Moed", "moedKatan"),
    (23, "Chagigah", "חגיגה", "Moed", "chagigah"),
    (24, "Yevamot", "יבמות", "Nashim", "yevamot"),
    (25, "Ketubot", "כתובות", "Nashim", "ketubot"),
    (26, "Nedarim", "נדרים", "Nashim", "nedarim"),
    (27, "Nazir", "נזיר", "Nashim", "nazir"),
    (28, "Sotah", "סוטה", "Nashim", "sotah"),
    (29, "Gittin", "גיטין", "Nashim", "gittin"),
    (30, "Kiddushin", "קידושין", "Nashim", "kiddushin"),
    (31, "Bava Kamma", "בבא קמא", "Nezikin", "bavaKamma"),
    (32, "Bava Metzia", "בבא מציעא", "Nezikin", "bavaMetzia"),
    (33, "Bava Batra", "בבא בתרא", "Nezikin", "bavaBatra"),
    (34, "Sanhedrin", "סנהדרין", "Nezikin", "sanhedrin"),
    (35, "Makkot", "מכות", "Nezikin", "makkot"),
    (36, "Shevuot", "שבועות", "Nezikin", "shevuot"),
    (37, "Eduyot", "עדויות", "Nezikin", "eduyot"),
    (38, "Avodah Zarah", "עבודה זרה", "Nezikin", "avodahZarah"),
    (39, "Pirkei Avot", "אבות", "Nezikin", "avot"),
    (40, "Horayot", "הוריות", "Nezikin", "horayot"),
    (41, "Zevachim", "זבחים", "Kodashim", "zevachim"),
    (42, "Menachot", "מנחות", "Kodashim", "menachot"),
    (43, "Chullin", "חולין", "Kodashim", "chullin"),
    (44, "Bekhorot", "בכורות", "Kodashim", "bekhorot"),
    (45, "Arakhin", "ערכין", "Kodashim", "arakhin"),
    (46, "Temurah", "תמורה", "Kodashim", "temurah"),
    (47, "Keritot", "כריתות", "Kodashim", "keritot"),
    (48, "Meilah", "מעילה", "Kodashim", "meilah"),
    (49, "Tamid", "תמיד", "Kodashim", "tamid"),
    (50, "Middot", "מידות", "Kodashim", "middot"),
    (51, "Kinnim", "קינים", "Kodashim", "kinnim"),
    (52, "Kelim", "כלים", "Tahorot", "kelim"),
    (53, "Oholot", "אהלות", "Tahorot", "oholot"),
    (54, "Negaim", "נגעים", "Tahorot", "negaim"),
    (55, "Parah", "פרה", "Tahorot", "parah"),
    (56, "Tahorot", "טהרות", "Tahorot", "tahorot"),
    (57, "Mikvaot", "מקוואות", "Tahorot", "mikvaot"),
    (58, "Niddah", "נידה", "Tahorot", "niddah"),
    (59, "Makhshirin", "מכשירין", "Tahorot", "makhshirin"),
    (60, "Zavim", "זבים", "Tahorot", "zavim"),
    (61, "Tevul Yom", "טבול יום", "Tahorot", "tevulYom"),
    (62, "Yadayim", "ידיים", "Tahorot", "yadayim"),
    (63, "Oktzin", "עוקצין", "Tahorot", "oktzin"),
]


def parse_mishnah_shapes() -> dict[str, tuple[int, int]]:
    src = (ROOT / "Talmud" / "Index" / "Mishnah.lean").read_text(encoding="utf-8")
    out: dict[str, tuple[int, int]] = {}
    for m in re.finditer(r"\|\s*\.(\w+)\s*=>\s*\[([^\]]+)\]", src):
        ctor = m.group(1)
        nums = [int(x.strip()) for x in m.group(2).split(",") if x.strip()]
        out[ctor] = (len(nums), sum(nums))
    return out


def count_lean_repo_stats() -> tuple[int, int]:
    lean_files = list((ROOT / "Talmud").rglob("*.lean")) + [ROOT / "Talmud.lean"]
    lean_files = [p for p in lean_files if p.exists()]
    thm_count = 0
    for p in lean_files:
        text = p.read_text(encoding="utf-8")
        thm_count += len(re.findall(r"(?m)^(?:private\s+)?theorem\s+", text))
    return len(lean_files), thm_count


def main() -> None:
    summary = json.loads((ROOT / "data" / "summary.json").read_text(encoding="utf-8"))
    bavli_list = json.loads((ROOT / "data" / "tractates.json").read_text(encoding="utf-8"))
    bavli_by_title = {t["title"]: t for t in bavli_list}
    mishnah_shapes = parse_mishnah_shapes()

    # Load v2 merged routing (5,349 amudim)
    routing_rows = [
        json.loads(line)
        for line in (LAYER2 / "routing_v2.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    routing_labels = Counter(r["label"] for r in routing_rows)
    routing_by_tr_label: dict[str, Counter] = defaultdict(Counter)
    for r in routing_rows:
        routing_by_tr_label[r["tractate"]][r["label"]] += 1

    # Load v1 + v2 formalise readings
    readings: dict[tuple[str, str, int], dict] = {}
    v1_cost = 0.0
    v2_cost = 0.0
    for fname, is_v2 in [("formalise.jsonl", False), ("formalise_v2.jsonl", True)]:
        p = LAYER2 / fname
        if not p.exists():
            continue
        for line in p.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            key = (r["tractate"], r["daf"], int(r["sample"]))
            readings[key] = r
            c = float(r.get("cost_usd", 0.0) or 0.0)
            if is_v2:
                v2_cost += c
            else:
                v1_cost += c

    total_readings = len(readings)
    first_pass_ok = sum(1 for r in readings.values() if r.get("first_pass_ok"))
    post_repair_ok = sum(1 for r in readings.values() if r.get("final_ok"))

    # Group by (tractate, daf) to count consensus applicability
    by_amud: dict[tuple[str, str], list[dict]] = defaultdict(list)
    for r in readings.values():
        by_amud[(r["tractate"], r["daf"])].append(r)

    unanimous_app = 0
    majority_app = 0
    rejected_ooc = 0
    consensus_by_kernel: Counter = Counter()
    consensus_by_tractate: Counter = Counter()
    for (tr, daf), items in by_amud.items():
        app_votes = sum(1 for it in items if it.get("applicable_pred") and it.get("final_ok"))
        if app_votes >= 2:
            if app_votes == 3:
                unanimous_app += 1
            else:
                majority_app += 1
            k = items[0]["kernel"]
            consensus_by_kernel[k] += 1
            consensus_by_tractate[tr] += 1
        else:
            rejected_ooc += 1

    # Load emitted consensus theorems
    consensus_thms = [
        json.loads(line)
        for line in (LAYER2 / "consensus_theorems.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]

    role_counts = Counter(t["role"] for t in consensus_thms)
    thms_by_kernel = Counter(t["kernel"] for t in consensus_thms)
    tr_by_kernel: dict[str, set[str]] = defaultdict(set)
    thms_by_tractate = Counter(t["tractate"] for t in consensus_thms)
    seder_by_title = {title: seder for _, title, _, seder, _ in SHAS_63}

    ui_theorems = []
    universal_count = 0
    exact_multi_count = 0
    for idx, t in enumerate(consensus_thms):
        stmt = t["lean_statement"]
        is_univ = 1 if ("∀" in stmt or "forall " in stmt) else 0
        universal_count += is_univ
        sv = int(t.get("statement_votes", 1))
        if sv >= 2:
            exact_multi_count += 1
        tr_by_kernel[t["kernel"]].add(t["tractate"])
        ui_theorems.append({
            "i": idx,
            "tr": t["tractate"],
            "sd": seder_by_title.get(t["tractate"], ""),
            "daf": t["daf"],
            "ref": t["ref"],
            "k": t["kernel"],
            "r": t["role"],
            "av": int(t.get("applicability_votes", 3)),
            "sv": sv,
            "u": is_univ,
            "n": t["theorem_name"],
            "q": t["quote"],
            "s": stmt,
            "p": t["lean_proof"],
        })

    # Build kernel summary array sorted by compiled theorems desc
    kernels_summary = []
    for k in ALL_14_KERNELS:
        cands = int(routing_labels.get(k, 0))
        cons = int(consensus_by_kernel.get(k, 0))
        yield_pct = round((cons / cands) * 100, 1) if cands else 0.0
        kernels_summary.append({
            "kernel": k,
            "candidates": cands,
            "consensusAmudim": cons,
            "yieldPct": yield_pct,
            "theorems": int(thms_by_kernel.get(k, 0)),
            "tractates": len(tr_by_kernel.get(k, set())),
        })
    kernels_summary.sort(key=lambda x: (-x["theorems"], -x["candidates"], x["kernel"]))

    # Build 63-tractate atlas array
    tractates_ui = []
    total_mishnayot = 0
    for order, title, he, seder, ctor in SHAS_63:
        m_ch, m_cnt = mishnah_shapes.get(ctor, (0, 0))
        total_mishnayot += m_cnt
        b = bavli_by_title.get(title)
        tr_labels = routing_by_tr_label.get(title, Counter())
        by_kernel = {k: int(tr_labels.get(k, 0)) for k in ALL_14_KERNELS}
        candidates = sum(by_kernel.values())
        if b:
            tractates_ui.append({
                "order": order,
                "title": title,
                "he": he,
                "seder": seder,
                "hasBavli": True,
                "mishnahChapters": m_ch,
                "mishnayot": m_cnt,
                "amudim": int(b["nonEmptyAmudim"]),
                "segments": int(b["totalSegments"]),
                "words": int(b["totalWords"]),
                "verifiedRefs": int(b["verifiedRefs"]),
                "danglingRefs": int(b["danglingRefs"]),
                "teiku": int(b["teiku"]),
                "teyuvta": int(b["teyuvta"]),
                "kushya": int(b["kushya"]),
                "terutz": int(b["terutz"]),
                "faults": int(b["totalFaults"]),
                "aggadah": int(tr_labels.get("Aggadah", 0)),
                "otherHalakha": int(tr_labels.get("OtherHalakha", 0)),
                "candidates": candidates,
                "consensusAmudim": int(consensus_by_tractate.get(title, 0)),
                "theorems": int(thms_by_tractate.get(title, 0)),
                "byKernel": by_kernel,
            })
        else:
            tractates_ui.append({
                "order": order,
                "title": title,
                "he": he,
                "seder": seder,
                "hasBavli": False,
                "mishnahChapters": m_ch,
                "mishnayot": m_cnt,
                "amudim": 0,
                "segments": 0,
                "words": 0,
                "verifiedRefs": 0,
                "danglingRefs": 0,
                "teiku": 0,
                "teyuvta": 0,
                "kushya": 0,
                "terutz": 0,
                "faults": 0,
                "aggadah": 0,
                "otherHalakha": 0,
                "candidates": 0,
                "consensusAmudim": 0,
                "theorems": 0,
                "byKernel": by_kernel,
            })

    lean_files, total_theorems_all = count_lean_repo_stats()

    # Exact routing cost (v1 + v2)
    v1_route_summary = json.loads((LAYER2 / "routing_summary.json").read_text(encoding="utf-8"))
    v2_route_summary = json.loads((LAYER2 / "routing_v2_summary.json").read_text(encoding="utf-8"))
    route_cost = round(float(v1_route_summary.get("total_cost_usd", 5.91)) + float(v2_route_summary.get("v2_routing_cost_usd", 4.30)), 2)
    formalise_cost = round(v1_cost + v2_cost, 2)
    total_cost = round(route_cost + formalise_cost, 2)

    consensus_tractates = sum(1 for tr in bavli_by_title if thms_by_tractate.get(tr, 0) > 0)
    in_kernel_amudim = sum(int(routing_labels.get(k, 0)) for k in ALL_14_KERNELS)

    payload = {
        "meta": {
            "leanVersion": "4.36.0",
            "repoUrl": "https://github.com/baceituno/lean-talmud",
            "kernelCount": len(ALL_14_KERNELS),
            "totalShasTractates": len(SHAS_63),
            "totalBavliTractates": len(bavli_list),
            "mishnahOnlyTractates": len(SHAS_63) - len(bavli_list),
            "totalMishnayot": total_mishnayot,
            "totalTractates": len(bavli_list),
            "totalAmudim": int(summary["totalAmudim"]),
            "totalSegments": int(summary["totalSegments"]),
            "totalWords": int(summary["totalWords"]),
            "verifiedRefs": int(summary["verifiedRefs"]),
            "danglingRefs": int(summary["danglingRefs"]),
            "totalTeiku": int(summary["dialectics"]["teiku"]),
            "totalTeyuvta": int(summary["dialectics"]["teyuvta"]),
            "leanFiles": lean_files,
            "totalTheoremsAll": total_theorems_all,
            "layer2Theorems": len(ui_theorems),
            "inKernelAmudim": in_kernel_amudim,
            "inKernelPct": round((in_kernel_amudim / int(summary["totalAmudim"])) * 100, 1),
            "consensusAmudim": unanimous_app + majority_app,
            "consensusTractates": consensus_tractates,
            "unanimousApp": unanimous_app,
            "majorityApp": majority_app,
            "rejectedOutOfKernel": rejected_ooc,
            "firstPassPct": round((first_pass_ok / total_readings) * 100, 2) if total_readings else 0.0,
            "postRepairPct": round((post_repair_ok / total_readings) * 100, 2) if total_readings else 0.0,
            "totalReadings": total_readings,
            "routeCostUsd": route_cost,
            "formaliseCostUsd": formalise_cost,
            "totalCostUsd": total_cost,
            "universalTheorems": universal_count,
            "exactMultiReadTheorems": exact_multi_count,
        },
        "routingLabels": dict(routing_labels),
        "kernels": kernels_summary,
        "roles": dict(role_counts),
        "tractates": tractates_ui,
        "theorems": ui_theorems,
    }

    js_text = "window.TALMUD_DATA = " + json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + ";\n"
    UI_DATA_PATH.write_text(js_text, encoding="utf-8")
    size_mb = UI_DATA_PATH.stat().st_size / (1024 * 1024)
    print(f"Wrote {UI_DATA_PATH} ({size_mb:.2f} MB)")
    print(json.dumps(payload["meta"], indent=2))


if __name__ == "__main__":
    main()
