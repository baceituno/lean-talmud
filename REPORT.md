# Verification Report

All counts below are generated deterministically from the Sefaria William Davidson Edition (Vocalized Aramaic) and cross-checked by Lean 4.36.0 (`decide +kernel`, zero `sorry`, zero `native_decide`, zero custom axioms).

## Corpus Coverage

| Metric | Count |
|---|---:|
| Babylonian Talmud tractates | 37 |
| Non-empty amudim | 5,349 |
| Primary Hebrew/Aramaic segments | 81,793 |
| Words in primary text | 1,855,550 |
| Indexed Mishnah tractates | 63 |
| Indexed Tanakh books | 39 |
| Kernel-proved valid cross-references | 55,548 |
| Kernel-proved dangling cross-references | 52 |
| Chapter-level citations (tracked separately) | 1,015 |
| External Talmud links (Yerushalmi / Minor Tractates) | 7,983 |

## Faults and Open Dialectical Gaps

| Kind | Family | Count |
|---|---|---:|
| `openTeiku` | dialectics | 318 |
| `decisiveTeyuvta` | dialectics | 308 |
| `danglingTanakhRef` | reference | 51 |
| `danglingMishnahRef` | reference | 1 |
| `emptyAmudInSpan` | structure | 1 |
| `nonStandardStart` | structure | 1 |
| `unmappedMishnah` | coverage | 1 |
| **Total** | | **681** |

## Tractate-by-Tractate Breakdown (All 37 Tractates)

| Tractate | Seder | Span | Amudim | Segments | Verified Refs | Dangling | Unmapped Mishnayot | Kushyot | Terutzim | Teyuvtot | Teikus |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Berakhot | Seder Zeraim | 2a–64a | 125 | 2,749 | 2,014 | 3 | 0 | 141 | 81 | 10 | 3 |
| Shabbat | Seder Moed | 2a–157b | 312 | 3,778 | 3,013 | 0 | 0 | 263 | 110 | 20 | 22 |
| Eruvin | Seder Moed | 2a–105a | 207 | 3,646 | 1,652 | 1 | 0 | 176 | 87 | 16 | 3 |
| Pesachim | Seder Moed | 2a–121b | 240 | 3,519 | 2,386 | 1 | 0 | 197 | 95 | 15 | 7 |
| Rosh Hashanah | Seder Moed | 2a–35a | 67 | 1,025 | 835 | 0 | 0 | 38 | 20 | 1 | 1 |
| Yoma | Seder Moed | 2a–88a | 173 | 2,271 | 2,033 | 2 | 0 | 124 | 43 | 9 | 10 |
| Sukkah | Seder Moed | 2a–56b | 110 | 1,361 | 1,204 | 1 | 0 | 69 | 36 | 13 | 3 |
| Beitzah | Seder Moed | 2a–40b | 78 | 1,151 | 583 | 1 | 0 | 78 | 36 | 2 | 2 |
| Taanit | Seder Moed | 2a–31a | 59 | 895 | 714 | 1 | 0 | 40 | 19 | 4 | 1 |
| Megillah | Seder Moed | 2a–32a | 61 | 1,213 | 1,293 | 4 | 0 | 46 | 14 | 3 | 0 |
| Moed Katan | Seder Moed | 2a–29a | 55 | 1,026 | 466 | 0 | 0 | 59 | 17 | 1 | 9 |
| Chagigah | Seder Moed | 2a–27a | 51 | 735 | 680 | 1 | 0 | 45 | 22 | 0 | 2 |
| Yevamot | Seder Nashim | 2a–122b | 242 | 3,869 | 2,557 | 1 | 0 | 114 | 46 | 19 | 7 |
| Ketubot | Seder Nashim | 2a–112b | 222 | 3,038 | 1,718 | 2 | 0 | 165 | 71 | 16 | 13 |
| Nedarim | Seder Nashim | 2a–91b | 180 | 1,509 | 921 | 0 | 0 | 70 | 19 | 13 | 0 |
| Nazir | Seder Nashim | 2a–66b | 129 | 1,299 | 898 | 2 | 0 | 36 | 10 | 4 | 8 |
| Sotah | Seder Nashim | 2a–49b | 96 | 1,635 | 1,735 | 3 | 0 | 38 | 18 | 3 | 9 |
| Gittin | Seder Nashim | 2a–90b | 178 | 2,992 | 1,461 | 1 | 0 | 134 | 63 | 9 | 9 |
| Kiddushin | Seder Nashim | 2a–82b | 162 | 2,406 | 2,109 | 3 | 0 | 87 | 61 | 11 | 8 |
| Bava Kamma | Seder Nezikin | 2a–119b | 236 | 4,314 | 2,101 | 2 | 0 | 153 | 82 | 14 | 24 |
| Bava Metzia | Seder Nezikin | 2a–119a | 235 | 3,660 | 1,797 | 2 | 0 | 177 | 106 | 19 | 13 |
| Bava Batra | Seder Nezikin | 2a–176b | 350 | 3,804 | 2,047 | 0 | 0 | 162 | 61 | 11 | 26 |
| Sanhedrin | Seder Nezikin | 2a–113b | 224 | 4,171 | 3,803 | 7 | 0 | 111 | 41 | 4 | 5 |
| Makkot | Seder Nezikin | 2a–24b | 46 | 709 | 881 | 1 | 0 | 55 | 24 | 0 | 2 |
| Shevuot | Seder Nezikin | 2a–49b | 96 | 1,555 | 1,201 | 0 | 0 | 48 | 13 | 5 | 10 |
| Avodah Zarah | Seder Nezikin | 2a–76b | 150 | 2,131 | 1,232 | 4 | 0 | 123 | 41 | 6 | 9 |
| Horayot | Seder Nezikin | 2a–14a | 25 | 451 | 402 | 1 | 0 | 13 | 6 | 1 | 5 |
| Zevachim | Seder Kodashim | 2a–120b | 238 | 3,817 | 2,900 | 4 | 0 | 121 | 36 | 8 | 17 |
| Menachot | Seder Kodashim | 2a–110a | 217 | 3,783 | 2,808 | 0 | 0 | 148 | 59 | 8 | 28 |
| Chullin | Seder Kodashim | 2a–142a | 281 | 4,393 | 2,480 | 1 | 0 | 174 | 77 | 8 | 29 |
| Bekhorot | Seder Kodashim | 2a–61a | 119 | 1,957 | 1,267 | 0 | 0 | 74 | 36 | 11 | 4 |
| Arakhin | Seder Kodashim | 2a–34a | 65 | 1,183 | 916 | 2 | 0 | 61 | 26 | 1 | 6 |
| Temurah | Seder Kodashim | 2a–34a | 65 | 1,150 | 845 | 0 | 0 | 56 | 29 | 26 | 13 |
| Keritot | Seder Kodashim | 2a–28b | 54 | 1,211 | 860 | 0 | 0 | 54 | 13 | 3 | 0 |
| Meilah | Seder Kodashim | 2a–22a | 41 | 515 | 319 | 0 | 0 | 20 | 3 | 1 | 1 |
| Tamid | Seder Kodashim | 25b–33b | 17 | 207 | 193 | 0 | 1 | 7 | 1 | 0 | 0 |
| Niddah | Seder Tahorot | 2a–73a | 143 | 2,665 | 1,224 | 1 | 0 | 95 | 34 | 13 | 9 |
