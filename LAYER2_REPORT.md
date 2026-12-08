# Layer 2 Whole-Talmud Formalization Report

High-precision Layer 2 execution across all 5,349 non-empty amudim of all 37 tractates of the Babylonian Talmud (Sefaria William Davidson Edition), verified under Lean 4.36.0 (`lake build`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

## Headline Metrics

- **Stage 1 routing (`gemini_3_flash`, `reasoning_effort=low`)**: 5,349 / 5,349 amudim classified (0 errors, $5.91 USD).
- **Stage 2 three-pass formalization (`claude_sonnet_5_5`, 3 independent readings per amud)**: 4,260 / 4,260 readings completed across all 1,420 candidate amudim (0 API errors, $35.59 USD; **$41.50 USD combined**).
- **Verification pass rate**: 4,231/4,260 (99.32%) first-pass and 4,260/4,260 (100.00%) post-repair (<= 2 compiler-feedback rounds) passing Lean 4.36.0 compilation, verbatim Hebrew/Aramaic quote provenance, non-triviality, and zero forbidden tokens.
- **Three-pass majority consensus**: 392 consensus-applicable amudim (324 unanimous 3/3, 68 majority 2/3) and 1,028 consensus-rejected out-of-kernel amudim (950 unanimous 3/3, 78 majority 2/3); 100% of candidate amudim reached >= 2/3 consensus.
- **Compiled Lean 4 corpus output**: **1,140 verified Lean 4 theorems** emitted across **34 / 37 tractates** (`Talmud/Semantics/Corpus/`), including 185 universally quantified (`∀`) theorems, 816 multi-clause/implication/inequality theorems, and 316 theorems matching character-for-character across multiple independent readings (across 208 amudim).

## Whole-Shas Stage 1 Routing Census (5,349 amudim)

| Domain Label | Amudim | Share of Bavli |
|---|---:|---:|
| `OtherHalakha` | 3,591 | 67.1% |
| `Status` | 444 | 8.3% |
| `Aggadah` | 338 | 6.3% |
| `Liability` | 283 | 5.3% |
| `MetaRules` | 263 | 4.9% |
| `Authority` | 224 | 4.2% |
| `Deontic` | 206 | 3.9% |
| **Total** | **5,349** | **100.0%** |

## Stage 2 Consensus Yield by Layer 2 Kernel

| Kernel | Routed Candidates | Consensus Applicable (>=2/3) | Yield | Emitted Lean 4 Theorems |
|---|---:|---:|---:|---:|
| `Talmud.Semantics.Status` | 444 | 109 | 24.5% | 307 |
| `Talmud.Semantics.Liability` | 283 | 103 | 36.4% | 314 |
| `Talmud.Semantics.Deontic` | 206 | 103 | 50.0% | 298 |
| `Talmud.Semantics.MetaRules` | 263 | 52 | 19.8% | 151 |
| `Talmud.Semantics.Authority` | 224 | 25 | 11.2% | 70 |
| **Total** | **1,420** | **392** | **27.6%** | **1,140** |

## Per-Tractate Breakdown (All 37 Tractates)

| Tractate | Seder | Total Amudim | Routed Candidates | Consensus Amudim | Emitted Lean 4 Theorems | Aggadah Amudim |
|---|---|---:|---:|---:|---:|---:|
| Berakhot | Seder Zeraim | 125 | 6 | 1 | 2 | 22 |
| Shabbat | Seder Moed | 312 | 28 | 6 | 16 | 26 |
| Eruvin | Seder Moed | 207 | 21 | 9 | 27 | 6 |
| Pesachim | Seder Moed | 240 | 41 | 14 | 40 | 16 |
| Rosh Hashanah | Seder Moed | 67 | 12 | 3 | 8 | 7 |
| Yoma | Seder Moed | 173 | 15 | 7 | 21 | 19 |
| Sukkah | Seder Moed | 110 | 7 | 2 | 6 | 4 |
| Beitzah | Seder Moed | 78 | 13 | 11 | 33 | 0 |
| Taanit | Seder Moed | 59 | 1 | 0 | 0 | 21 |
| Megillah | Seder Moed | 61 | 3 | 2 | 6 | 14 |
| Moed Katan | Seder Moed | 55 | 5 | 1 | 4 | 4 |
| Chagigah | Seder Moed | 51 | 6 | 1 | 2 | 12 |
| Yevamot | Seder Nashim | 242 | 116 | 28 | 83 | 3 |
| Ketubot | Seder Nashim | 222 | 81 | 32 | 88 | 7 |
| Nedarim | Seder Nashim | 180 | 134 | 22 | 61 | 10 |
| Nazir | Seder Nashim | 129 | 67 | 20 | 55 | 1 |
| Sotah | Seder Nashim | 96 | 19 | 2 | 5 | 25 |
| Gittin | Seder Nashim | 178 | 77 | 22 | 62 | 10 |
| Kiddushin | Seder Nashim | 162 | 58 | 14 | 41 | 4 |
| Bava Kamma | Seder Nezikin | 236 | 209 | 89 | 274 | 1 |
| Bava Metzia | Seder Nezikin | 235 | 40 | 5 | 12 | 10 |
| Bava Batra | Seder Nezikin | 350 | 59 | 11 | 32 | 15 |
| Sanhedrin | Seder Nezikin | 224 | 98 | 10 | 28 | 56 |
| Makkot | Seder Nezikin | 46 | 31 | 4 | 11 | 2 |
| Shevuot | Seder Nezikin | 96 | 35 | 7 | 21 | 0 |
| Avodah Zarah | Seder Nezikin | 150 | 17 | 7 | 21 | 17 |
| Horayot | Seder Nezikin | 25 | 15 | 0 | 0 | 1 |
| Zevachim | Seder Kodashim | 238 | 39 | 11 | 33 | 1 |
| Menachot | Seder Kodashim | 217 | 20 | 4 | 11 | 4 |
| Chullin | Seder Kodashim | 281 | 62 | 25 | 76 | 7 |
| Bekhorot | Seder Kodashim | 119 | 21 | 3 | 7 | 1 |
| Arakhin | Seder Kodashim | 65 | 5 | 1 | 2 | 3 |
| Temurah | Seder Kodashim | 65 | 14 | 2 | 5 | 1 |
| Keritot | Seder Kodashim | 54 | 19 | 6 | 20 | 1 |
| Meilah | Seder Kodashim | 41 | 5 | 2 | 5 | 1 |
| Tamid | Seder Kodashim | 17 | 0 | 0 | 0 | 2 |
| Niddah | Seder Tahorot | 143 | 21 | 8 | 22 | 4 |
