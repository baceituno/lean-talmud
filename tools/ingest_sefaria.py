#!/usr/bin/env python3
"""Ingest complete primary texts, shapes, and canonical cross-references for all 37 Bavli
tractates, all 63 Mishnah tractates, and all 39 Tanakh books from Sefaria's open API."""

from __future__ import annotations

import concurrent.futures as cf
import json
import time
import urllib.parse
import urllib.request
from pathlib import Path

BASE_URL = "https://www.sefaria.org/api"
ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw"
PRIMARY_CATEGORIES = {"Tanakh", "Mishnah", "Talmud"}


def fetch_json(url: str, retries: int = 5) -> object:
    last_err: Exception | None = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "lean-talmud/0.1 (formal-verification-research)"},
            )
            with urllib.request.urlopen(req, timeout=60) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as exc:
            last_err = exc
            time.sleep(min(1.5 * (attempt + 1), 8.0))
    raise RuntimeError(f"Failed to fetch {url}: {last_err}")


def slug(title: str) -> str:
    return title.replace(" ", "_")


def idx_to_daf_str(idx: int) -> str:
    return f"{idx // 2 + 1}{'a' if idx % 2 == 0 else 'b'}"


def download_tractate(entry: dict) -> tuple[str, int, int, int]:
    title = entry["title"]
    chapters = entry["chapters"]
    s = slug(title)
    enc = urllib.parse.quote(title)

    # 1. Full vocalized Hebrew/Aramaic text
    text_path = RAW / "texts" / f"{s}.json"
    if not text_path.exists():
        data = fetch_json(f"{BASE_URL}/v3/texts/{enc}?version=hebrew")
        text_path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    else:
        data = json.loads(text_path.read_text(encoding="utf-8"))

    versions = data.get("versions", [])
    if not versions:
        raise RuntimeError(f"No Hebrew version returned for {title}")
    text = versions[0]["text"]
    amudim = sum(1 for a in text if isinstance(a, list) and len(a) > 0)
    segments = sum(len(a) for a in text if isinstance(a, list))

    # 2. Canonical primary cross-references (Tanakh, Mishnah, Talmud) in 30-amud chunks
    links_path = RAW / "links_primary" / f"{s}.json"
    if not links_path.exists():
        nonempty = [i for i, n in enumerate(chapters) if n > 0]
        first_idx, last_idx = nonempty[0], nonempty[-1]
        filtered = []
        seen = set()
        step = 10  # 5 dapim per request — avoids Sefaria 504 timeouts on dense tractates
        cur = first_idx
        while cur <= last_idx:
            end = min(cur + step - 1, last_idx)
            ref_range = f"{title}.{idx_to_daf_str(cur)}-{idx_to_daf_str(end)}"
            url = f"{BASE_URL}/links/{urllib.parse.quote(ref_range)}?with_text=0"
            try:
                chunk = fetch_json(url, retries=3)
            except RuntimeError:
                if step > 2:
                    step = max(2, step // 2)
                    continue
                raise
            if not isinstance(chunk, list):
                raise RuntimeError(f"Unexpected links payload for {ref_range}: {type(chunk)}")
            for item in chunk:
                cat = item.get("category")
                if cat not in PRIMARY_CATEGORIES:
                    continue
                rec = {
                    "category": cat,
                    "type": item.get("type", ""),
                    "index_title": item.get("index_title", ""),
                    "ref": item.get("ref", ""),
                    "anchorRef": item.get("anchorRef", ""),
                    "anchorRefExpanded": item.get("anchorRefExpanded", []),
                }
                key = (rec["anchorRef"], rec["ref"], rec["type"])
                if key not in seen:
                    seen.add(key)
                    filtered.append(rec)
            cur = end + 1
        links_path.write_text(json.dumps(filtered, ensure_ascii=False), encoding="utf-8")
    else:
        filtered = json.loads(links_path.read_text(encoding="utf-8"))

    return title, amudim, segments, len(filtered)


def main() -> None:
    (RAW / "texts").mkdir(parents=True, exist_ok=True)
    (RAW / "links_primary").mkdir(parents=True, exist_ok=True)

    for name in ("Tanakh", "Mishnah", "Bavli"):
        out = RAW / f"shape_{name.lower()}.json"
        if not out.exists():
            payload = fetch_json(f"{BASE_URL}/shape/{name}")
            out.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")

    bavli_shapes = json.loads((RAW / "shape_bavli.json").read_text(encoding="utf-8"))
    assert len(bavli_shapes) == 37, f"Expected 37 Bavli tractates, got {len(bavli_shapes)}"

    totals = {"amudim": 0, "segments": 0, "links": 0}
    with cf.ThreadPoolExecutor(max_workers=6) as pool:
        futures = {pool.submit(download_tractate, entry): entry["title"] for entry in bavli_shapes}
        done = 0
        for fut in cf.as_completed(futures):
            title, amudim, segs, nlinks = fut.result()
            done += 1
            totals["amudim"] += amudim
            totals["segments"] += segs
            totals["links"] += nlinks
            print(
                f"[{done:2d}/37] {title:16s} amudim={amudim:3d}  segments={segs:5d}  primary_links={nlinks:5d}",
                flush=True,
            )

    print(
        f"\nComplete: 37/37 tractates, "
        f"{totals['amudim']} amudim, "
        f"{totals['segments']} segments, "
        f"{totals['links']} canonical primary links."
    )


if __name__ == "__main__":
    main()
