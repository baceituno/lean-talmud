# Layer 2 Whole-Talmud Formalization Report (14 Semantic Kernels)

High-precision Layer 2 execution across all 5,349 non-empty amudim of all 37 tractates of the Babylonian Talmud (Sefaria William Davidson Edition) across 14 closed decidable Lean 4.36.0 semantic kernels (`lake build`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

## Headline Metrics

- **Stage 1 routing (`gemini_3_flash`, `reasoning_effort=low`)**: 5,349 / 5,349 amudim classified across 14 Halakha & Torah kernels + Aggadah/OtherHalakha (0 errors, $10.21 USD).
- **Stage 2 three-pass formalization (`claude_sonnet_5_5`, 3 independent readings per amud)**: 14,856 readings completed across 4,952 candidate amudim ($127.34 USD; **$137.56 USD combined**).
- **Verification pass rate**: 14,787/14,856 (99.54%) first-pass and 14,855/14,856 (99.99%) post-repair (<= 2 compiler-feedback rounds) passing Lean 4.36.0 compilation, verbatim Hebrew/Aramaic quote provenance, non-triviality, and zero forbidden tokens.
- **Three-pass majority consensus**: 1,095 consensus-applicable amudim (904 unanimous 3/3, 191 majority 2/3) and 3,857 consensus-rejected out-of-kernel amudim (3,621 unanimous 3/3, 236 majority 2/3).
- **Compiled Lean 4 corpus output**: **3,184 verified Lean 4 theorems** emitted across **35 / 37 tractates** (`Talmud/Semantics/Corpus/`), including 552 universally quantified (`∀`) theorems, 2,156 multi-clause/implication/inequality theorems, and 938 theorems matching character-for-character across multiple independent readings (across 598 amudim).

## Whole-Shas Stage 1 Routing Census (5,349 amudim)

| Domain Label | Amudim | Share of Bavli |
|---|---:|---:|
| `TempleAndPurity` | 1,143 | 21.4% |
| `CivilLaw` | 620 | 11.6% |
| `Status` | 444 | 8.3% |
| `FamilyStatus` | 439 | 8.2% |
| `Shabbat` | 426 | 8.0% |
| `Aggadah` | 341 | 6.4% |
| `Moed` | 337 | 6.3% |
| `Liability` | 283 | 5.3% |
| `MetaRules` | 263 | 4.9% |
| `Authority` | 224 | 4.2% |
| `Kashrut` | 217 | 4.1% |
| `BerachotAndTefillah` | 212 | 4.0% |
| `Deontic` | 206 | 3.9% |
| `Mitzvot` | 82 | 1.5% |
| `EthicsAndNoahide` | 56 | 1.0% |
| `OtherHalakha` | 56 | 1.0% |
| **Total** | **5,349** | **100.0%** |

## Stage 2 Consensus Yield by Layer 2 Kernel (14 Kernels)

| Kernel | Routed Candidates | Consensus Applicable (>=2/3) | Yield | Emitted Lean 4 Theorems |
|---|---:|---:|---:|---:|
| `Talmud.Semantics.Shabbat` | 426 | 168 | 39.4% | 505 |
| `Talmud.Semantics.TempleAndPurity` | 1,143 | 173 | 15.1% | 488 |
| `Talmud.Semantics.Liability` | 283 | 103 | 36.4% | 314 |
| `Talmud.Semantics.Status` | 444 | 109 | 24.5% | 307 |
| `Talmud.Semantics.FamilyStatus` | 439 | 106 | 24.1% | 300 |
| `Talmud.Semantics.Deontic` | 206 | 103 | 50.0% | 298 |
| `Talmud.Semantics.CivilLaw` | 620 | 62 | 10.0% | 190 |
| `Talmud.Semantics.Kashrut` | 217 | 60 | 27.6% | 177 |
| `Talmud.Semantics.MetaRules` | 263 | 52 | 19.8% | 151 |
| `Talmud.Semantics.Moed` | 337 | 46 | 13.6% | 126 |
| `Talmud.Semantics.BerachotAndTefillah` | 212 | 41 | 19.3% | 124 |
| `Talmud.Semantics.Mitzvot` | 82 | 32 | 39.0% | 93 |
| `Talmud.Semantics.Authority` | 224 | 25 | 11.2% | 70 |
| `Talmud.Semantics.EthicsAndNoahide` | 56 | 15 | 26.8% | 41 |
| **Total** | **4,952** | **1,095** | **22.1%** | **3,184** |

## Per-Tractate Breakdown (All 37 Tractates)

| Tractate | Seder | Total Amudim | Routed Candidates | Consensus Amudim | Emitted Lean 4 Theorems | Aggadah Amudim |
|---|---|---:|---:|---:|---:|---:|
| Berakhot | Seder Zeraim | 125 | 102 | 31 | 95 | 22 |
| Shabbat | Seder Moed | 312 | 286 | 128 | 379 | 26 |
| Eruvin | Seder Moed | 207 | 201 | 45 | 134 | 6 |
| Pesachim | Seder Moed | 240 | 222 | 42 | 120 | 16 |
| Rosh Hashanah | Seder Moed | 67 | 60 | 8 | 22 | 7 |
| Yoma | Seder Moed | 173 | 153 | 23 | 67 | 20 |
| Sukkah | Seder Moed | 110 | 106 | 25 | 71 | 4 |
| Beitzah | Seder Moed | 78 | 78 | 30 | 83 | 0 |
| Taanit | Seder Moed | 59 | 38 | 0 | 0 | 21 |
| Megillah | Seder Moed | 61 | 47 | 4 | 12 | 14 |
| Moed Katan | Seder Moed | 55 | 35 | 2 | 7 | 4 |
| Chagigah | Seder Moed | 51 | 39 | 11 | 32 | 12 |
| Yevamot | Seder Nashim | 242 | 239 | 66 | 189 | 3 |
| Ketubot | Seder Nashim | 222 | 215 | 40 | 111 | 7 |
| Nedarim | Seder Nashim | 180 | 152 | 27 | 76 | 10 |
| Nazir | Seder Nashim | 129 | 119 | 23 | 63 | 1 |
| Sotah | Seder Nashim | 96 | 70 | 5 | 15 | 26 |
| Gittin | Seder Nashim | 178 | 167 | 58 | 166 | 11 |
| Kiddushin | Seder Nashim | 162 | 158 | 56 | 163 | 4 |
| Bava Kamma | Seder Nezikin | 236 | 235 | 92 | 281 | 1 |
| Bava Metzia | Seder Nezikin | 235 | 225 | 46 | 143 | 10 |
| Bava Batra | Seder Nezikin | 350 | 334 | 22 | 62 | 15 |
| Sanhedrin | Seder Nezikin | 224 | 168 | 25 | 71 | 56 |
| Makkot | Seder Nezikin | 46 | 44 | 4 | 11 | 2 |
| Shevuot | Seder Nezikin | 96 | 93 | 11 | 32 | 0 |
| Avodah Zarah | Seder Nezikin | 150 | 127 | 25 | 72 | 17 |
| Horayot | Seder Nezikin | 25 | 24 | 0 | 0 | 1 |
| Zevachim | Seder Kodashim | 238 | 237 | 72 | 208 | 1 |
| Menachot | Seder Kodashim | 217 | 213 | 35 | 94 | 4 |
| Chullin | Seder Kodashim | 281 | 274 | 75 | 223 | 7 |
| Bekhorot | Seder Kodashim | 119 | 118 | 9 | 25 | 1 |
| Arakhin | Seder Kodashim | 65 | 62 | 6 | 16 | 3 |
| Temurah | Seder Kodashim | 65 | 64 | 6 | 16 | 1 |
| Keritot | Seder Kodashim | 54 | 53 | 8 | 26 | 1 |
| Meilah | Seder Kodashim | 41 | 40 | 15 | 43 | 1 |
| Tamid | Seder Kodashim | 17 | 15 | 1 | 3 | 2 |
| Niddah | Seder Tahorot | 143 | 139 | 19 | 53 | 4 |
