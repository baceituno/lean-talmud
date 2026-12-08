#!/usr/bin/env python3
"""Deterministic Lean 4 code generator for `lean-talmud`.

Reads Sefaria primary texts, subdivision shapes, and canonical cross-references for all
37 Babylonian Talmud tractates, 63 Mishnah tractates, and 39 Tanakh books, and generates:
  - Talmud/Index/Tanakh.lean, Talmud/Index/Mishnah.lean
  - Talmud/Bavli/<Tractate>.lean (37 files) + Talmud/Bavli/All.lean
  - Talmud/Refs/<Tractate>.lean (37 files) + Talmud/Refs/All.lean
  - Talmud/Dialectics/<Tractate>.lean (37 files) + Talmud/Dialectics/All.lean
  - Talmud/Faults/<Tractate>.lean (37 files) + Talmud/Faults/All.lean
  - Talmud.lean
  - data/tractates.json, data/summary.json, data/dialectics.csv, data/faults.jsonl
  - REPORT.md

Every generated theorem is proved directly in Lean's kernel (`decide +kernel`), with zero
`sorry`, zero `native_decide`, and zero custom axioms.
"""

from __future__ import annotations

import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw"
DATA = ROOT / "data"

BAVLI_MAP: dict[str, tuple[str, str]] = {
    "Berakhot": ("berakhot", "Berakhot"),
    "Shabbat": ("shabbat", "Shabbat"),
    "Eruvin": ("eruvin", "Eruvin"),
    "Pesachim": ("pesachim", "Pesachim"),
    "Rosh Hashanah": ("roshHashanah", "RoshHashanah"),
    "Yoma": ("yoma", "Yoma"),
    "Sukkah": ("sukkah", "Sukkah"),
    "Beitzah": ("beitzah", "Beitzah"),
    "Taanit": ("taanit", "Taanit"),
    "Megillah": ("megillah", "Megillah"),
    "Moed Katan": ("moedKatan", "MoedKatan"),
    "Chagigah": ("chagigah", "Chagigah"),
    "Yevamot": ("yevamot", "Yevamot"),
    "Ketubot": ("ketubot", "Ketubot"),
    "Nedarim": ("nedarim", "Nedarim"),
    "Nazir": ("nazir", "Nazir"),
    "Sotah": ("sotah", "Sotah"),
    "Gittin": ("gittin", "Gittin"),
    "Kiddushin": ("kiddushin", "Kiddushin"),
    "Bava Kamma": ("bavaKamma", "BavaKamma"),
    "Bava Metzia": ("bavaMetzia", "BavaMetzia"),
    "Bava Batra": ("bavaBatra", "BavaBatra"),
    "Sanhedrin": ("sanhedrin", "Sanhedrin"),
    "Makkot": ("makkot", "Makkot"),
    "Shevuot": ("shevuot", "Shevuot"),
    "Avodah Zarah": ("avodahZarah", "AvodahZarah"),
    "Horayot": ("horayot", "Horayot"),
    "Zevachim": ("zevachim", "Zevachim"),
    "Menachot": ("menachot", "Menachot"),
    "Chullin": ("chullin", "Chullin"),
    "Bekhorot": ("bekhorot", "Bekhorot"),
    "Arakhin": ("arakhin", "Arakhin"),
    "Temurah": ("temurah", "Temurah"),
    "Keritot": ("keritot", "Keritot"),
    "Meilah": ("meilah", "Meilah"),
    "Tamid": ("tamid", "Tamid"),
    "Niddah": ("niddah", "Niddah"),
}

MISHNAH_MAP: dict[str, str] = {
    "Mishnah Berakhot": "berakhot",
    "Mishnah Peah": "peah",
    "Mishnah Demai": "demai",
    "Mishnah Kilayim": "kilayim",
    "Mishnah Sheviit": "sheviit",
    "Mishnah Terumot": "terumot",
    "Mishnah Maasrot": "maasrot",
    "Mishnah Maaser Sheni": "maaserSheni",
    "Mishnah Challah": "challah",
    "Mishnah Orlah": "orlah",
    "Mishnah Bikkurim": "bikkurim",
    "Mishnah Shabbat": "shabbat",
    "Mishnah Eruvin": "eruvin",
    "Mishnah Pesachim": "pesachim",
    "Mishnah Shekalim": "shekalim",
    "Mishnah Yoma": "yoma",
    "Mishnah Sukkah": "sukkah",
    "Mishnah Beitzah": "beitzah",
    "Mishnah Rosh Hashanah": "roshHashanah",
    "Mishnah Ta'anit": "taanit",
    "Mishnah Megillah": "megillah",
    "Mishnah Moed Katan": "moedKatan",
    "Mishnah Chagigah": "chagigah",
    "Mishnah Yevamot": "yevamot",
    "Mishnah Ketubot": "ketubot",
    "Mishnah Nedarim": "nedarim",
    "Mishnah Nazir": "nazir",
    "Mishnah Sotah": "sotah",
    "Mishnah Gittin": "gittin",
    "Mishnah Kiddushin": "kiddushin",
    "Mishnah Bava Kamma": "bavaKamma",
    "Mishnah Bava Metzia": "bavaMetzia",
    "Mishnah Bava Batra": "bavaBatra",
    "Mishnah Sanhedrin": "sanhedrin",
    "Mishnah Makkot": "makkot",
    "Mishnah Shevuot": "shevuot",
    "Mishnah Eduyot": "eduyot",
    "Mishnah Avodah Zarah": "avodahZarah",
    "Pirkei Avot": "avot",
    "Mishnah Horayot": "horayot",
    "Mishnah Zevachim": "zevachim",
    "Mishnah Menachot": "menachot",
    "Mishnah Chullin": "chullin",
    "Mishnah Bekhorot": "bekhorot",
    "Mishnah Arakhin": "arakhin",
    "Mishnah Temurah": "temurah",
    "Mishnah Keritot": "keritot",
    "Mishnah Meilah": "meilah",
    "Mishnah Tamid": "tamid",
    "Mishnah Middot": "middot",
    "Mishnah Kinnim": "kinnim",
    "Mishnah Kelim": "kelim",
    "Mishnah Oholot": "oholot",
    "Mishnah Negaim": "negaim",
    "Mishnah Parah": "parah",
    "Mishnah Tahorot": "tahorot",
    "Mishnah Mikvaot": "mikvaot",
    "Mishnah Niddah": "niddah",
    "Mishnah Makhshirin": "makhshirin",
    "Mishnah Zavim": "zavim",
    "Mishnah Tevul Yom": "tevulYom",
    "Mishnah Yadayim": "yadayim",
    "Mishnah Oktzin": "oktzin",
}

TANAKH_MAP: dict[str, str] = {
    "Genesis": "genesis",
    "Exodus": "exodus",
    "Leviticus": "leviticus",
    "Numbers": "numbers",
    "Deuteronomy": "deuteronomy",
    "Joshua": "joshua",
    "Judges": "judges",
    "I Samuel": "iSamuel",
    "II Samuel": "iiSamuel",
    "I Kings": "iKings",
    "II Kings": "iiKings",
    "Isaiah": "isaiah",
    "Jeremiah": "jeremiah",
    "Ezekiel": "ezekiel",
    "Hosea": "hosea",
    "Joel": "joel",
    "Amos": "amos",
    "Obadiah": "obadiah",
    "Jonah": "jonah",
    "Micah": "micah",
    "Nahum": "nahum",
    "Habakkuk": "habakkuk",
    "Zephaniah": "zephaniah",
    "Haggai": "haggai",
    "Zechariah": "zechariah",
    "Malachi": "malachi",
    "Psalms": "psalms",
    "Proverbs": "proverbs",
    "Job": "job",
    "Song of Songs": "songOfSongs",
    "Ruth": "ruth",
    "Lamentations": "lamentations",
    "Ecclesiastes": "ecclesiastes",
    "Esther": "esther",
    "Daniel": "daniel",
    "Ezra": "ezra",
    "Nehemiah": "nehemiah",
    "I Chronicles": "iChronicles",
    "II Chronicles": "iiChronicles",
}

BAVLI_TO_MISHNAH_TITLE: dict[str, str] = {
    t: ("Mishnah Ta'anit" if t == "Taanit" else f"Mishnah {t}") for t in BAVLI_MAP
}

# Canonical Aramaic/Hebrew structural markers (evaluated on HTML- and niqqud-stripped text)
MARKER_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("mishnah", re.compile(r"(?:^|\s)מתני[׳']")),
    ("gemara", re.compile(r"(?:^|\s)גמ[׳']")),
    ("beraita", re.compile(r"(?:^|\s)(?:תנו רבנן|תניא אידך|תני חדא|תניא)(?=\s|$|[:.,?!״׳])")),
    ("kushya", re.compile(r"(?:^|\s)(?:מיתיבי|איתיביה|ורמינהו|ורמינהי|מתקיף לה|קשיא)(?=\s|$|[:.,?!״׳])")),
    ("terutz", re.compile(r"(?:^|\s)(?:לא קשיא|תרגמא|הכא במאי עסקינן|שאני התם)(?=\s|$|[:.,?!״׳])")),
    ("teyuvta", re.compile(r"(?:^|\s)(?:תיובתא|ותיובתא)(?=\s|$|[:.,?!״׳])")),
    ("teiku", re.compile(r"(?:^|\s)תיקו(?=\s|$|[:.,?!״׳])")),
    ("machloket", re.compile(r"(?:^|\s)(?:איתמר|פליגי|מחלוקת)(?=\s|$|[:.,?!״׳])")),
    ("halakha", re.compile(r"(?:^|\s)(?:והלכתא|הלכתא|הלכה כ)(?=\s|$|[:.,?!״׳\u05D0-\u05EA])")),
    ("prooftext", re.compile(r"(?:^|\s)(?:שנאמר|דכתיב|תלמוד לומר)(?=\s|$|[:.,?!״׳])")),
]


def clean_hebrew(text: str) -> str:
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"[\u0591-\u05C7]", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    return text


def count_words(text: str) -> int:
    cleaned = clean_hebrew(text)
    tokens = [w for w in re.split(r"[\s\-–—]+", cleaned) if re.search(r"[\u05D0-\u05EA0-9A-Za-z]", w)]
    return len(tokens)


def build_nat_tree_literal(counts: list[int]) -> str:
    """Emit a pre-balanced `NatTree` literal directly so Lean kernel lookups are O(log n)."""
    pairs = [(i, v) for i, v in enumerate(counts) if v > 0]

    def rec(lo: int, hi: int) -> str:
        if lo >= hi:
            return ".leaf"
        mid = (lo + hi) // 2
        k, v = pairs[mid]
        left = rec(lo, mid)
        right = rec(mid + 1, hi)
        if left == ".leaf" and right == ".leaf":
            return f"(.node {k} {v} .leaf .leaf)"
        return f"(.node {k} {v} {left} {right})"

    return rec(0, len(pairs))


def idx_to_daf_str(idx: int) -> str:
    return f"{idx // 2 + 1}{'a' if idx % 2 == 0 else 'b'}"


def daf_str_to_idx(daf_str: str) -> int | None:
    m = re.fullmatch(r"(\d+)([ab])", daf_str.strip())
    if not m:
        return None
    daf = int(m.group(1))
    side = 0 if m.group(2) == "a" else 1
    if daf < 1:
        return None
    return (daf - 1) * 2 + side


def parse_bavli_ref(ref: str, expected_title: str | None = None) -> tuple[str, int, int] | None:
    """Parse `<Tractate> <daf><a|b>:<seg>` (taking start segment of any range)."""
    if expected_title is not None:
        if not ref.startswith(expected_title + " "):
            return None
        title = expected_title
        rest = ref[len(expected_title) + 1 :].strip()
    else:
        matched = None
        for t in sorted(BAVLI_MAP.keys(), key=len, reverse=True):
            if ref.startswith(t + " "):
                matched = t
                break
        if matched is None:
            return None
        title = matched
        rest = ref[len(matched) + 1 :].strip()

    m = re.match(r"^(\d+[ab]):(\d+)", rest)
    if not m:
        return None
    idx = daf_str_to_idx(m.group(1))
    seg = int(m.group(2))
    if idx is None or seg < 1:
        return None
    return title, idx, seg


def parse_chapter_verse_ref(ref: str, title_map: dict[str, str]) -> tuple[str, int, int] | None:
    """Parse `<Book> <chap>:<item>` (exact item-level only; returns None for chapter-only refs)."""
    matched = None
    for t in sorted(title_map.keys(), key=len, reverse=True):
        if ref.startswith(t + " "):
            matched = t
            break
    if matched is None:
        return None
    rest = ref[len(matched) + 1 :].strip()
    m = re.match(r"^(\d+):(\d+)", rest)
    if not m:
        return None
    return matched, int(m.group(1)), int(m.group(2))


def write_tanakh_index(tanakh_shapes: list[dict]) -> dict[str, list[int]]:
    lookup: dict[str, list[int]] = {}
    lines = [
        "import Talmud.Kernel.Structure",
        "",
        "/-!",
        "# Canonical Tanakh index (all 39 books, chapter and verse counts)",
        "",
        "Generated deterministically from Sefaria's canonical Tanakh shape table.",
        "-/",
        "",
        "namespace Talmud.Index.Tanakh",
        "",
        "def chaptersOf : TanakhBook → List Nat",
    ]
    total_ch = 0
    total_v = 0
    for entry in tanakh_shapes:
        title = entry["title"]
        ctor = TANAKH_MAP[title]
        chs = [int(x) for x in entry["chapters"]]
        lookup[title] = chs
        total_ch += len(chs)
        total_v += sum(chs)
        lines.append(f"  | .{ctor} => [{', '.join(str(x) for x in chs)}]")

    lines.append("")
    lines.append("def treeOf : TanakhBook → NatTree")
    for entry in tanakh_shapes:
        title = entry["title"]
        ctor = TANAKH_MAP[title]
        lines.append(f"  | .{ctor} => {build_nat_tree_literal(lookup[title])}")

    lines.extend(
        [
            "",
            f"theorem total_tanakh_chapters : (allTanakhBooks.map (fun b => (chaptersOf b).length)).foldl (· + ·) 0 = {total_ch} := by",
            "  decide +kernel",
            "",
            f"theorem total_tanakh_verses : (allTanakhBooks.map (fun b => (chaptersOf b).foldl (· + ·) 0)).foldl (· + ·) 0 = {total_v} := by",
            "  decide +kernel",
            "",
            "end Talmud.Index.Tanakh",
            "",
        ]
    )
    (ROOT / "Talmud" / "Index" / "Tanakh.lean").write_text("\n".join(lines), encoding="utf-8")
    return lookup


def write_mishnah_index(mishnah_shapes: list[dict]) -> dict[str, list[int]]:
    lookup: dict[str, list[int]] = {}
    lines = [
        "import Talmud.Kernel.Structure",
        "",
        "/-!",
        "# Canonical Mishnah index (all 63 tractates, chapter and mishnah counts)",
        "",
        "Generated deterministically from Sefaria's canonical Mishnah shape table.",
        "-/",
        "",
        "namespace Talmud.Index.Mishnah",
        "",
        "def chaptersOf : MishnahTractate → List Nat",
    ]
    total_ch = 0
    total_m = 0
    for entry in mishnah_shapes:
        title = entry["title"]
        ctor = MISHNAH_MAP[title]
        chs = [int(x) for x in entry["chapters"]]
        lookup[title] = chs
        total_ch += len(chs)
        total_m += sum(chs)
        lines.append(f"  | .{ctor} => [{', '.join(str(x) for x in chs)}]")

    lines.append("")
    lines.append("def treeOf : MishnahTractate → NatTree")
    for entry in mishnah_shapes:
        title = entry["title"]
        ctor = MISHNAH_MAP[title]
        lines.append(f"  | .{ctor} => {build_nat_tree_literal(lookup[title])}")

    lines.extend(
        [
            "",
            f"theorem total_mishnah_chapters : (allMishnahTractates.map (fun m => (chaptersOf m).length)).foldl (· + ·) 0 = {total_ch} := by",
            "  decide +kernel",
            "",
            f"theorem total_mishnah_units : (allMishnahTractates.map (fun m => (chaptersOf m).foldl (· + ·) 0)).foldl (· + ·) 0 = {total_m} := by",
            "  decide +kernel",
            "",
            "end Talmud.Index.Mishnah",
            "",
        ]
    )
    (ROOT / "Talmud" / "Index" / "Mishnah.lean").write_text("\n".join(lines), encoding="utf-8")
    return lookup


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    tanakh_shapes = json.loads((RAW / "shape_tanakh.json").read_text(encoding="utf-8"))
    mishnah_shapes = json.loads((RAW / "shape_mishnah.json").read_text(encoding="utf-8"))
    bavli_shapes = json.loads((RAW / "shape_bavli.json").read_text(encoding="utf-8"))

    assert len(tanakh_shapes) == 39
    assert len(mishnah_shapes) == 63
    assert len(bavli_shapes) == 37

    tanakh_lookup = write_tanakh_index(tanakh_shapes)
    mishnah_lookup = write_mishnah_index(mishnah_shapes)

    # Pass 1: Load actual text segment counts for all 37 Bavli tractates
    bavli_seg_counts: dict[str, list[int]] = {}
    bavli_words: dict[str, int] = {}
    bavli_texts: dict[str, list[list[str]]] = {}

    for entry in bavli_shapes:
        title = entry["title"]
        slug = title.replace(" ", "_")
        data = json.loads((RAW / "texts" / f"{slug}.json").read_text(encoding="utf-8"))
        text = data["versions"][0]["text"]
        counts = [len(a) if isinstance(a, list) else 0 for a in text]
        words = sum(count_words(seg) for a in text if isinstance(a, list) for seg in a)
        bavli_seg_counts[title] = counts
        bavli_words[title] = words
        bavli_texts[title] = text

    # Pass 2: Generate Talmud/Bavli/<Tractate>.lean + Talmud/Bavli/All.lean
    tractate_meta: list[dict] = []
    for entry in bavli_shapes:
        title = entry["title"]
        ctor, mod = BAVLI_MAP[title]
        counts = bavli_seg_counts[title]
        nonempty_idxs = [i for i, n in enumerate(counts) if n > 0]
        first_amud, last_amud = nonempty_idxs[0], nonempty_idxs[-1]
        nonempty_count = len(nonempty_idxs)
        total_segs = sum(counts)
        total_words = bavli_words[title]
        gaps = [i for i in range(first_amud, last_amud + 1) if counts[i] == 0]

        tractate_meta.append(
            {
                "title": title,
                "heTitle": entry.get("heTitle", ""),
                "seder": entry.get("section", ""),
                "ctor": ctor,
                "mod": mod,
                "firstAmud": first_amud,
                "firstDaf": idx_to_daf_str(first_amud),
                "lastAmud": last_amud,
                "lastDaf": idx_to_daf_str(last_amud),
                "nonEmptyAmudim": nonempty_count,
                "totalSegments": total_segs,
                "totalWords": total_words,
                "gapsInSpan": gaps,
            }
        )

        lean_lines = [
            "import Talmud.Kernel.Structure",
            "",
            f"/-! # Babylonian Talmud: {title} ({entry.get('heTitle', '')}) -/",
            "",
            f"namespace Talmud.Bavli.{mod}",
            "",
            "def shape : TractateShape :=",
            f"  {{ tractate := .{ctor}",
            f"  , amudSegCounts := [{', '.join(str(x) for x in counts)}]",
            f"  , firstAmud := {first_amud}",
            f"  , lastAmud := {last_amud}",
            f"  , nonEmptyAmudim := {nonempty_count}",
            f"  , totalSegments := {total_segs}",
            f"  , totalWords := {total_words} }}",
            "",
            f"def tree : NatTree := {build_nat_tree_literal(counts)}",
            "",
            "theorem shape_consistent : shape.consistent = true := by decide +kernel",
            "",
            f"theorem gaps_exact : shape.gapsInSpan = [{', '.join(str(g) for g in gaps)}] := by decide +kernel",
            "",
            f"end Talmud.Bavli.{mod}",
            "",
        ]
        (ROOT / "Talmud" / "Bavli" / f"{mod}.lean").write_text("\n".join(lean_lines), encoding="utf-8")

    # Write Talmud/Bavli/All.lean
    all_bavli_lines = [f"import Talmud.Bavli.{m['mod']}" for m in tractate_meta]
    total_amudim = sum(m["nonEmptyAmudim"] for m in tractate_meta)
    total_segments = sum(m["totalSegments"] for m in tractate_meta)
    total_words = sum(m["totalWords"] for m in tractate_meta)
    all_bavli_lines.extend(
        [
            "",
            "/-! # Global index across all 37 tractates of the Babylonian Talmud -/",
            "",
            "namespace Talmud.Bavli",
            "",
            "def treeOf : Tractate → NatTree",
        ]
    )
    for m in tractate_meta:
        all_bavli_lines.append(f"  | .{m['ctor']} => {m['mod']}.tree")

    all_bavli_lines.extend(["", "def shapeOf : Tractate → TractateShape"])
    for m in tractate_meta:
        all_bavli_lines.append(f"  | .{m['ctor']} => {m['mod']}.shape")

    all_bavli_lines.extend(
        [
            "",
            "theorem all_tractates_consistent : allTractates.all (fun t => (shapeOf t).consistent) = true := by",
            "  decide +kernel",
            "",
            f"theorem total_bavli_amudim : (allTractates.map (fun t => (shapeOf t).nonEmptyAmudim)).foldl (· + ·) 0 = {total_amudim} := by",
            "  decide +kernel",
            "",
            f"theorem total_bavli_segments : (allTractates.map (fun t => (shapeOf t).totalSegments)).foldl (· + ·) 0 = {total_segments} := by",
            "  decide +kernel",
            "",
            f"theorem total_bavli_words : (allTractates.map (fun t => (shapeOf t).totalWords)).foldl (· + ·) 0 = {total_words} := by",
            "  decide +kernel",
            "",
            "end Talmud.Bavli",
            "",
        ]
    )
    (ROOT / "Talmud" / "Bavli" / "All.lean").write_text("\n".join(all_bavli_lines), encoding="utf-8")

    # Pass 3: Refs, Dialectics, and Faults for all 37 tractates
    all_faults_records: list[dict] = []
    dialectics_rows: list[dict] = []
    ref_totals = Counter()
    fault_totals = Counter()

    for m in tractate_meta:
        title = m["title"]
        ctor = m["ctor"]
        mod = m["mod"]
        slug = title.replace(" ", "_")
        counts = bavli_seg_counts[title]
        text = bavli_texts[title]
        links = json.loads((RAW / "links_primary" / f"{slug}.json").read_text(encoding="utf-8"))

        valid_refs: list[tuple[int, int, str, str]] = []
        dangling_refs: list[tuple[int, int, str, str, str]] = []  # (srcAmud, srcSeg, faultKind, refTargetLean, rawRef)
        mapped_mishnayot: set[tuple[int, int]] = set()
        mishnah_start_segs: set[tuple[int, int]] = set()
        chapter_level_refs = 0
        external_talmud_refs = 0
        seen_valid = set()
        seen_dangling = set()

        own_mishnah_title = BAVLI_TO_MISHNAH_TITLE[title]

        for item in links:
            anchor = item.get("anchorRef", "")
            parsed_src = parse_bavli_ref(anchor, expected_title=title)
            if parsed_src is None:
                continue
            _, src_amud, src_seg = parsed_src
            src_valid = 0 <= src_amud < len(counts) and 1 <= src_seg <= counts[src_amud]

            cat = item.get("category", "")
            ltype = item.get("type", "")
            dst_ref = item.get("ref", "")

            if cat == "Tanakh":
                parsed = parse_chapter_verse_ref(dst_ref, TANAKH_MAP)
                if parsed is None:
                    chapter_level_refs += 1
                    continue
                book, ch, vs = parsed
                b_ctor = TANAKH_MAP[book]
                target_lean = f".tanakh ⟨.{b_ctor}, {ch}, {vs}⟩"
                dst_ok = 1 <= ch <= len(tanakh_lookup[book]) and 1 <= vs <= tanakh_lookup[book][ch - 1]
                if src_valid and dst_ok:
                    key = (src_amud, src_seg, "tanakhQuote", target_lean)
                    if key not in seen_valid:
                        seen_valid.add(key)
                        valid_refs.append(key)
                else:
                    dkey = (src_amud, src_seg, "danglingTanakhRef", target_lean)
                    if dkey not in seen_dangling:
                        seen_dangling.add(dkey)
                        dangling_refs.append((src_amud, src_seg, "danglingTanakhRef", target_lean, dst_ref))

            elif cat == "Mishnah":
                parsed = parse_chapter_verse_ref(dst_ref, MISHNAH_MAP)
                if parsed is None:
                    chapter_level_refs += 1
                    continue
                m_title, ch, mi = parsed
                m_ctor = MISHNAH_MAP[m_title]
                kind = "mishnahInTalmud" if ltype == "mishnah in talmud" else "mishnahQuote"
                if kind == "mishnahInTalmud" and m_title == own_mishnah_title:
                    m_range = re.search(r"(\d+):(\d+)-(\d+)$", dst_ref)
                    if m_range:
                        r_ch, r_start, r_end = int(m_range.group(1)), int(m_range.group(2)), int(m_range.group(3))
                        for mm in range(r_start, r_end + 1):
                            mapped_mishnayot.add((r_ch, mm))
                    else:
                        mapped_mishnayot.add((ch, mi))
                    mishnah_start_segs.add((src_amud, src_seg))
                target_lean = f".mishnah ⟨.{m_ctor}, {ch}, {mi}⟩"
                dst_ok = 1 <= ch <= len(mishnah_lookup[m_title]) and 1 <= mi <= mishnah_lookup[m_title][ch - 1]
                if src_valid and dst_ok:
                    key = (src_amud, src_seg, kind, target_lean)
                    if key not in seen_valid:
                        seen_valid.add(key)
                        valid_refs.append(key)
                else:
                    dkey = (src_amud, src_seg, "danglingMishnahRef", target_lean)
                    if dkey not in seen_dangling:
                        seen_dangling.add(dkey)
                        dangling_refs.append((src_amud, src_seg, "danglingMishnahRef", target_lean, dst_ref))

            elif cat == "Talmud":
                parsed = parse_bavli_ref(dst_ref, expected_title=None)
                if parsed is None:
                    external_talmud_refs += 1
                    continue
                dst_title, dst_amud, dst_seg = parsed
                d_ctor, _ = BAVLI_MAP[dst_title]
                kind = "mesoratHashas" if ltype == "mesorat hashas" else "bavliLink"
                target_lean = f".bavli ⟨.{d_ctor}, {dst_amud}, {dst_seg}⟩"
                dst_counts = bavli_seg_counts[dst_title]
                dst_ok = 0 <= dst_amud < len(dst_counts) and 1 <= dst_seg <= dst_counts[dst_amud]
                if src_valid and dst_ok:
                    key = (src_amud, src_seg, kind, target_lean)
                    if key not in seen_valid:
                        seen_valid.add(key)
                        valid_refs.append(key)
                else:
                    dkey = (src_amud, src_seg, "danglingBavliRef", target_lean)
                    if dkey not in seen_dangling:
                        seen_dangling.add(dkey)
                        dangling_refs.append((src_amud, src_seg, "danglingBavliRef", target_lean, dst_ref))

        valid_refs.sort()
        ref_by_kind = Counter(r[2] for r in valid_refs)
        ref_totals["valid"] += len(valid_refs)
        ref_totals["dangling"] += len(dangling_refs)
        ref_totals["chapterLevel"] += chapter_level_refs
        ref_totals["externalTalmud"] += external_talmud_refs
        for k, v in ref_by_kind.items():
            ref_totals[f"kind_{k}"] += v

        # Emit Talmud/Refs/<Tractate>.lean in chunks of 200 so `decide +kernel` stays blazing fast
        chunk_size = 200
        chunks = [valid_refs[i : i + chunk_size] for i in range(0, len(valid_refs), chunk_size)]
        ref_lines = [
            "import Talmud.Kernel.Refs",
            "import Talmud.Index.Tanakh",
            "import Talmud.Index.Mishnah",
            "import Talmud.Bavli.All",
            "",
            f"/-! # Verified cross-references from {title} ({len(valid_refs)} valid links) -/",
            "",
            f"namespace Talmud.Refs.{mod}",
            "",
        ]
        for ci, ch_refs in enumerate(chunks):
            ref_lines.append(f"def chunk_{ci} : List Ref :=")
            ref_lines.append("  [ " + "\n  , ".join(f"⟨{a}, {s}, .{k}, {t}⟩" for a, s, k, t in ch_refs))
            ref_lines.append("  ]")
            ref_lines.append("")
            ref_lines.append(
                f"theorem chunk_{ci}_valid : refsAllValid .{ctor} Talmud.Bavli.treeOf "
                f"Talmud.Index.Mishnah.treeOf Talmud.Index.Tanakh.treeOf chunk_{ci} = true := by"
            )
            ref_lines.append("  decide +kernel")
            ref_lines.append("")

        ref_lines.append(f"def totalVerified : Nat := {len(valid_refs)}")
        if chunks:
            sum_expr = " + ".join(f"chunk_{ci}.length" for ci in range(len(chunks)))
            ref_lines.append(f"theorem totalVerified_eq : {sum_expr} = totalVerified := by decide +kernel")
        else:
            ref_lines.append("theorem totalVerified_eq : 0 = totalVerified := by decide +kernel")

        # Also prove every dangling ref is genuinely invalid in Lean's kernel!
        for di, (sa, ss, fk, tlean, raw_r) in enumerate(dangling_refs):
            ref_lines.append(f"-- Kernel-proved dangling reference: {raw_r}")
            ref_lines.append(
                f"theorem dangling_{di}_invalid : Ref.valid .{ctor} Talmud.Bavli.treeOf "
                f"Talmud.Index.Mishnah.treeOf Talmud.Index.Tanakh.treeOf ⟨{sa}, {ss}, .bavliLink, {tlean}⟩ = false := by"
            )
            ref_lines.append("  decide +kernel")

        ref_lines.append(f"\nend Talmud.Refs.{mod}\n")
        (ROOT / "Talmud" / "Refs" / f"{mod}.lean").write_text("\n".join(ref_lines), encoding="utf-8")

        # Dialectical scan across every segment of the tractate
        marker_counts: Counter[str] = Counter()
        teiku_hits: list[tuple[int, int]] = []
        teyuvta_hits: list[tuple[int, int]] = []

        for amud_idx, amud_segs in enumerate(text):
            if not isinstance(amud_segs, list):
                continue
            for seg_i, raw_seg in enumerate(amud_segs, 1):
                cleaned = clean_hebrew(raw_seg)
                matched_mishnah = False
                for mname, pat in MARKER_PATTERNS:
                    if pat.search(cleaned):
                        marker_counts[mname] += 1
                        if mname == "mishnah":
                            matched_mishnah = True
                        elif mname == "teiku":
                            teiku_hits.append((amud_idx, seg_i))
                        elif mname == "teyuvta":
                            teyuvta_hits.append((amud_idx, seg_i))
                if not matched_mishnah and (amud_idx, seg_i) in mishnah_start_segs:
                    marker_counts["mishnah"] += 1

        d_row = {
            "tractate": title,
            "seder": m["seder"],
            "mishnah": marker_counts["mishnah"],
            "gemara": marker_counts["gemara"],
            "beraita": marker_counts["beraita"],
            "kushya": marker_counts["kushya"],
            "terutz": marker_counts["terutz"],
            "teyuvta": marker_counts["teyuvta"],
            "teiku": marker_counts["teiku"],
            "machloket": marker_counts["machloket"],
            "halakha": marker_counts["halakha"],
            "prooftext": marker_counts["prooftext"],
        }
        dialectics_rows.append(d_row)

        dial_lines = [
            "import Talmud.Kernel.Dialectics",
            f"import Talmud.Bavli.{mod}",
            "",
            f"/-! # Dialectical audit of {title} -/",
            "",
            f"namespace Talmud.Dialectics.{mod}",
            "",
            "def summary : DialecticsSummary :=",
            f"  {{ tractate := .{ctor}",
            f"  , mishnah := {d_row['mishnah']}",
            f"  , gemara := {d_row['gemara']}",
            f"  , beraita := {d_row['beraita']}",
            f"  , kushya := {d_row['kushya']}",
            f"  , terutz := {d_row['terutz']}",
            f"  , teyuvta := {d_row['teyuvta']}",
            f"  , teiku := {d_row['teiku']}",
            f"  , machloket := {d_row['machloket']}",
            f"  , halakha := {d_row['halakha']}",
            f"  , prooftext := {d_row['prooftext']} }}",
            "",
            "def teikuHits : List MoveHit :=",
            "  [" + ", ".join(f"⟨{a}, {s}, .teiku⟩" for a, s in teiku_hits) + "]",
            "",
            "def teyuvtaHits : List MoveHit :=",
            "  [" + ", ".join(f"⟨{a}, {s}, .teyuvta⟩" for a, s in teyuvta_hits) + "]",
            "",
            f"theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel",
            f"theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel",
            f"theorem teiku_valid : hitsAllValid .{ctor} Talmud.Bavli.{mod}.tree teikuHits = true := by decide +kernel",
            f"theorem teyuvta_valid : hitsAllValid .{ctor} Talmud.Bavli.{mod}.tree teyuvtaHits = true := by decide +kernel",
            "",
            f"end Talmud.Dialectics.{mod}",
            "",
        ]
        (ROOT / "Talmud" / "Dialectics" / f"{mod}.lean").write_text("\n".join(dial_lines), encoding="utf-8")

        # Faults for this tractate
        tract_faults: list[tuple[int, int, str, str, str]] = []  # (amud, seg, kind, evidence, detail)
        for gap_idx in m["gapsInSpan"]:
            tract_faults.append(
                (gap_idx, 0, "emptyAmudInSpan", "provedStructure", f"Empty amud {idx_to_daf_str(gap_idx)} inside folio span")
            )
        if m["firstAmud"] != 2:
            tract_faults.append(
                (m["firstAmud"], 0, "nonStandardStart", "provedStructure", f"Tractate begins at {m['firstDaf']} instead of 2a")
            )
        for sa, ss, fk, _, raw_r in dangling_refs:
            # seg_for_loc: if source segment itself is invalid, record seg = 0 so Fault.locOk reflects structural ref error
            src_ok = 0 <= sa < len(counts) and 1 <= ss <= counts[sa]
            tract_faults.append((sa, ss if src_ok else 0, fk, "provedReference", f"Out-of-bounds target `{raw_r}` from {idx_to_daf_str(sa)}:{ss}"))

        # Unmapped Mishnayot in the tractate's corresponding Mishnah
        own_m_chs = mishnah_lookup[own_mishnah_title]
        unmapped_mishnayot = 0
        for ch_idx, m_cnt in enumerate(own_m_chs, 1):
            for m_idx in range(1, m_cnt + 1):
                if (ch_idx, m_idx) not in mapped_mishnayot:
                    unmapped_mishnayot += 1
                    tract_faults.append(
                        (ch_idx, 0, "unmappedMishnah", "provedReference", f"{own_mishnah_title} {ch_idx}:{m_idx} has no `mishnah in talmud` link in Bavli {title}")
                    )

        for a, s in teiku_hits:
            tract_faults.append((a, s, "openTeiku", "provedTextMarker", f"Explicit unresolved `תיקו` at {title} {idx_to_daf_str(a)}:{s}"))
        for a, s in teyuvta_hits:
            tract_faults.append((a, s, "decisiveTeyuvta", "provedTextMarker", f"Formal refutation `תיובתא` at {title} {idx_to_daf_str(a)}:{s}"))

        for a, s, fk, ev, detail in tract_faults:
            fault_totals[fk] += 1
            all_faults_records.append(
                {
                    "tractate": title,
                    "seder": m["seder"],
                    "amudIdx": a,
                    "daf": idx_to_daf_str(a) if fk != "unmappedMishnah" else f"Ch.{a}",
                    "seg": s,
                    "kind": fk,
                    "evidence": ev,
                    "detail": detail,
                }
            )

        fault_lines = [
            "import Talmud.Kernel.Fault",
            f"import Talmud.Bavli.{mod}",
            "",
            f"/-! # Kernel-checked faults and open dialectical gaps in {title} ({len(tract_faults)} items) -/",
            "",
            f"namespace Talmud.Faults.{mod}",
            "",
            "def faults : List Fault :=",
            "  [" + "\n  , ".join(f"⟨.{ctor}, {a}, {s}, .{fk}, .{ev}⟩" for a, s, fk, ev, _ in tract_faults) + "]",
            "",
            f"theorem fault_count : faults.length = {len(tract_faults)} := by decide +kernel",
            "",
            f"theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.{mod}.tree) = true := by decide +kernel",
            "",
            f"end Talmud.Faults.{mod}",
            "",
        ]
        (ROOT / "Talmud" / "Faults" / f"{mod}.lean").write_text("\n".join(fault_lines), encoding="utf-8")

        m["verifiedRefs"] = len(valid_refs)
        m["danglingRefs"] = len(dangling_refs)
        m["chapterLevelRefs"] = chapter_level_refs
        m["externalTalmudRefs"] = external_talmud_refs
        m["unmappedMishnayot"] = unmapped_mishnayot
        m["teiku"] = len(teiku_hits)
        m["teyuvta"] = len(teyuvta_hits)
        m["kushya"] = marker_counts["kushya"]
        m["terutz"] = marker_counts["terutz"]
        m["beraita"] = marker_counts["beraita"]
        m["totalFaults"] = len(tract_faults)

    # Write Talmud/Refs/All.lean
    refs_all_lines = [f"import Talmud.Refs.{m['mod']}" for m in tractate_meta]
    refs_all_lines.extend(
        [
            "",
            "/-! # Corpus-wide cross-reference totals across all 37 Bavli tractates -/",
            "",
            "namespace Talmud.Refs",
            "",
            "def verifiedByTractate : Tractate → Nat",
        ]
    )
    for m in tractate_meta:
        refs_all_lines.append(f"  | .{m['ctor']} => {m['mod']}.totalVerified")
    refs_all_lines.extend(
        [
            "",
            f"theorem total_verified_refs : (allTractates.map verifiedByTractate).foldl (· + ·) 0 = {ref_totals['valid']} := by",
            "  decide +kernel",
            "",
            "end Talmud.Refs",
            "",
        ]
    )
    (ROOT / "Talmud" / "Refs" / "All.lean").write_text("\n".join(refs_all_lines), encoding="utf-8")

    # Write Talmud/Dialectics/All.lean
    dial_all_lines = [f"import Talmud.Dialectics.{m['mod']}" for m in tractate_meta]
    tot_teiku = sum(r["teiku"] for r in dialectics_rows)
    tot_teyuvta = sum(r["teyuvta"] for r in dialectics_rows)
    tot_kushya = sum(r["kushya"] for r in dialectics_rows)
    tot_terutz = sum(r["terutz"] for r in dialectics_rows)
    tot_beraita = sum(r["beraita"] for r in dialectics_rows)
    dial_all_lines.extend(
        [
            "",
            "/-! # Corpus-wide dialectical totals across all 37 Bavli tractates -/",
            "",
            "namespace Talmud.Dialectics",
            "",
            "def summaryOf : Tractate → DialecticsSummary",
        ]
    )
    for m in tractate_meta:
        dial_all_lines.append(f"  | .{m['ctor']} => {m['mod']}.summary")
    dial_all_lines.extend(
        [
            "",
            f"theorem total_teiku : (allTractates.map (fun t => (summaryOf t).teiku)).foldl (· + ·) 0 = {tot_teiku} := by decide +kernel",
            f"theorem total_teyuvta : (allTractates.map (fun t => (summaryOf t).teyuvta)).foldl (· + ·) 0 = {tot_teyuvta} := by decide +kernel",
            f"theorem total_kushya : (allTractates.map (fun t => (summaryOf t).kushya)).foldl (· + ·) 0 = {tot_kushya} := by decide +kernel",
            f"theorem total_terutz : (allTractates.map (fun t => (summaryOf t).terutz)).foldl (· + ·) 0 = {tot_terutz} := by decide +kernel",
            f"theorem total_beraita : (allTractates.map (fun t => (summaryOf t).beraita)).foldl (· + ·) 0 = {tot_beraita} := by decide +kernel",
            "",
            "end Talmud.Dialectics",
            "",
        ]
    )
    (ROOT / "Talmud" / "Dialectics" / "All.lean").write_text("\n".join(dial_all_lines), encoding="utf-8")

    # Write Talmud/Faults/All.lean
    faults_all_lines = [f"import Talmud.Faults.{m['mod']}" for m in tractate_meta]
    total_faults = len(all_faults_records)
    faults_all_lines.extend(
        [
            "",
            "/-! # Corpus-wide faults and open dialectical gaps across all 37 Bavli tractates -/",
            "",
            "namespace Talmud.Faults",
            "",
            "def faultsOf : Tractate → List Fault",
        ]
    )
    for m in tractate_meta:
        faults_all_lines.append(f"  | .{m['ctor']} => {m['mod']}.faults")
    faults_all_lines.extend(
        [
            "",
            f"theorem total_faults : (allTractates.map (fun t => (faultsOf t).length)).foldl (· + ·) 0 = {total_faults} := by",
            "  decide +kernel",
            "",
            "end Talmud.Faults",
            "",
        ]
    )
    (ROOT / "Talmud" / "Faults" / "All.lean").write_text("\n".join(faults_all_lines), encoding="utf-8")

    # Write root Talmud.lean
    root_lean = """import Talmud.Kernel.Basic
import Talmud.Kernel.Structure
import Talmud.Kernel.Refs
import Talmud.Kernel.Dialectics
import Talmud.Kernel.Fault
import Talmud.Index.Tanakh
import Talmud.Index.Mishnah
import Talmud.Bavli.All
import Talmud.Refs.All
import Talmud.Dialectics.All
import Talmud.Faults.All
import Talmud.Semantics.Liability
import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.Authority
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Sugyot.BavaKamma2a
import Talmud.Semantics.Sugyot.Keritot14a
import Talmud.Semantics.Sugyot.BeitDinLoophole
import Talmud.Semantics.Sugyot.Gittin74a
import Talmud.Semantics.Sugyot.DayoAndRov
"""
    (ROOT / "Talmud.lean").write_text(root_lean, encoding="utf-8")

    # Write data/ artifacts
    (DATA / "tractates.json").write_text(json.dumps(tractate_meta, ensure_ascii=False, indent=2), encoding="utf-8")
    summary_obj = {
        "tractates": len(tractate_meta),
        "mishnahTractates": len(mishnah_shapes),
        "tanakhBooks": len(tanakh_shapes),
        "totalAmudim": total_amudim,
        "totalSegments": total_segments,
        "totalWords": total_words,
        "verifiedRefs": ref_totals["valid"],
        "danglingRefs": ref_totals["dangling"],
        "chapterLevelRefs": ref_totals["chapterLevel"],
        "externalTalmudRefs": ref_totals["externalTalmud"],
        "refsByKind": {k.removeprefix("kind_"): v for k, v in ref_totals.items() if k.startswith("kind_")},
        "dialectics": {
            k: sum(r[k] for r in dialectics_rows)
            for k in ("mishnah", "gemara", "beraita", "kushya", "terutz", "teyuvta", "teiku", "machloket", "halakha", "prooftext")
        },
        "faults": dict(fault_totals),
        "totalFaults": total_faults,
    }
    (DATA / "summary.json").write_text(json.dumps(summary_obj, ensure_ascii=False, indent=2), encoding="utf-8")

    with (DATA / "dialectics.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(dialectics_rows[0].keys()))
        writer.writeheader()
        writer.writerows(dialectics_rows)

    with (DATA / "faults.jsonl").open("w", encoding="utf-8") as fh:
        for rec in all_faults_records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    # Generate REPORT.md from exact numbers
    rep = [
        "# Verification Report",
        "",
        "All counts below are generated deterministically from the Sefaria William Davidson Edition (Vocalized Aramaic) and cross-checked by Lean 4.36.0 (`decide +kernel`, zero `sorry`, zero `native_decide`, zero custom axioms).",
        "",
        "## Corpus Coverage",
        "",
        "| Metric | Count |",
        "|---|---:|",
        f"| Babylonian Talmud tractates | {summary_obj['tractates']} |",
        f"| Non-empty amudim | {summary_obj['totalAmudim']:,} |",
        f"| Primary Hebrew/Aramaic segments | {summary_obj['totalSegments']:,} |",
        f"| Words in primary text | {summary_obj['totalWords']:,} |",
        f"| Indexed Mishnah tractates | {summary_obj['mishnahTractates']} |",
        f"| Indexed Tanakh books | {summary_obj['tanakhBooks']} |",
        f"| Kernel-proved valid cross-references | {summary_obj['verifiedRefs']:,} |",
        f"| Kernel-proved dangling cross-references | {summary_obj['danglingRefs']:,} |",
        f"| Chapter-level citations (tracked separately) | {summary_obj['chapterLevelRefs']:,} |",
        f"| External Talmud links (Yerushalmi / Minor Tractates) | {summary_obj['externalTalmudRefs']:,} |",
        "",
        "## Faults and Open Dialectical Gaps",
        "",
        "| Kind | Family | Count |",
        "|---|---|---:|",
    ]
    fam_map = {
        "emptyAmudInSpan": "structure",
        "nonStandardStart": "structure",
        "danglingBavliRef": "reference",
        "danglingMishnahRef": "reference",
        "danglingTanakhRef": "reference",
        "unmappedMishnah": "coverage",
        "openTeiku": "dialectics",
        "decisiveTeyuvta": "dialectics",
    }
    for fk, cnt in sorted(fault_totals.items(), key=lambda x: -x[1]):
        rep.append(f"| `{fk}` | {fam_map[fk]} | {cnt:,} |")
    rep.append(f"| **Total** | | **{total_faults:,}** |")
    rep.extend(
        [
            "",
            "## Tractate-by-Tractate Breakdown (All 37 Tractates)",
            "",
            "| Tractate | Seder | Span | Amudim | Segments | Verified Refs | Dangling | Unmapped Mishnayot | Kushyot | Terutzim | Teyuvtot | Teikus |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for m in tractate_meta:
        rep.append(
            f"| {m['title']} | {m['seder']} | {m['firstDaf']}–{m['lastDaf']} | {m['nonEmptyAmudim']} | "
            f"{m['totalSegments']:,} | {m['verifiedRefs']:,} | {m['danglingRefs']} | {m['unmappedMishnayot']} | "
            f"{m['kushya']:,} | {m['terutz']:,} | {m['teyuvta']} | {m['teiku']} |"
        )
    rep.append("")
    (ROOT / "REPORT.md").write_text("\n".join(rep), encoding="utf-8")
    print(json.dumps(summary_obj, indent=2))


if __name__ == "__main__":
    main()
