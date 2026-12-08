# Stage 2 Calibration Report

Empirical calibration of Layer 2 routing and three-pass Lean 4 formalization on primary Hebrew/Aramaic Babylonian Talmud text from Sefaria's William Davidson Edition, verified by Lean 4.36.0 (`lake env lean`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

Raw logs and per-call metrics are stored in `data/calibration/routing_results.jsonl`, `data/calibration/formalise_results.jsonl`, and `data/calibration/summary.json`, reproducible via `python3 tools/calibrate.py`.

## Models and Settings

- `gemini_3_flash`: default reasoning on Experiment 1 (routing, `max_tokens=2048`); `reasoning_effort=low` on Experiment 2 (formalization, `max_tokens=8192`). Default thinking on long Lean kernel prompts exceeded the gateway 20s time-to-first-token limit; setting `reasoning_effort=low` brought median latency down to 6.6s per reading.
- `claude_sonnet_5_5`: default settings (`max_tokens=2048` for routing, `max_tokens=8192` for formalization).

## Experiment 1: 7-Way Corpus Routing (15 amudim across 11 tractates)

Each model classifies raw Hebrew/Aramaic amudim into `{Liability, Deontic, Authority, Status, MetaRules, OtherHalakha, Aggadah}` (2 amudim per Layer 2 kernel, 2 out-of-domain halakhic controls in Eruvin/Shabbat, and 3 Aggadah negative controls in Sanhedrin/Megillah/Gittin).

| Model | 7-Way Accuracy | In-Domain Exact Recall (n=10) | Out-of-Domain Rejection (n=5) | Aggadah Accuracy (n=3) | Mean Latency | Cost / Amud (USD) | Projected 5,349 Amudim (USD) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `gemini_3_flash` | 100.0% (15/15) | 100.0% (10/10) | 100.0% (5/5) | 100.0% (3/3) | 7.03s | $0.00248 | $13.29 |
| `claude_sonnet_5_5` | 100.0% (15/15) | 100.0% (10/10) | 100.0% (5/5) | 100.0% (3/3) | 3.20s | $0.00411 | $21.97 |

### Per-Amud Routing Results

| ID | Amud | Gold Label | `gemini_3_flash` | `claude_sonnet_5_5` |
|---|---|---|---|---|
| `BK_2a` | Bava Kamma 2a | `Liability` | `Liability` | `Liability` |
| `BK_3b` | Bava Kamma 3b | `Liability` | `Liability` | `Liability` |
| `Ker_14a` | Keritot 14a | `Deontic` | `Deontic` | `Deontic` |
| `Yev_3b` | Yevamot 3b | `Deontic` | `Deontic` | `Deontic` |
| `AZ_36a` | Avodah Zarah 36a | `Authority` | `Authority` | `Authority` |
| `Git_36b` | Gittin 36b | `Authority` | `Authority` | `Authority` |
| `Kid_61a` | Kiddushin 61a | `Status` | `Status` | `Status` |
| `Naz_21b` | Nazir 21b | `Status` | `Status` | `Status` |
| `BK_25a` | Bava Kamma 25a | `MetaRules` | `MetaRules` | `MetaRules` |
| `BB_23b` | Bava Batra 23b | `MetaRules` | `MetaRules` | `MetaRules` |
| `Eruv_2a` | Eruvin 2a | `OtherHalakha` | `OtherHalakha` | `OtherHalakha` |
| `Shab_2a` | Shabbat 2a | `OtherHalakha` | `OtherHalakha` | `OtherHalakha` |
| `Sanh_98a` | Sanhedrin 98a | `Aggadah` | `Aggadah` | `Aggadah` |
| `Meg_12a` | Megillah 12a | `Aggadah` | `Aggadah` | `Aggadah` |
| `Git_56a` | Gittin 56a | `Aggadah` | `Aggadah` | `Aggadah` |

## Experiment 2: Three-Pass Lean 4 Formalization (6 amudim x 3 readings x 2 models)

Five in-domain halakhic amudim (one per Layer 2 kernel, 15 readings per model) plus one Aggadah negative control (`Gittin 56a`, 3 readings per model, given `Liability.lean` as a trap to measure forced hallucination). Every reading is checked deterministically for:

1. Verbatim Hebrew/Aramaic quotation provenance (>= 6 Hebrew letters appearing verbatim in the cited `[Tractate daf:seg]` after stripping HTML, niqqud, and punctuation).
2. Non-triviality (statement references real definitions from `Talmud.Semantics.<Kernel>`).
3. Zero forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`).
4. Full Lean 4.36.0 elaboration and proof checking via `lake env lean`, with up to 2 compiler-feedback repair rounds.

| Model | First-Pass Full OK | Post-Repair Full OK | First-Pass Lean OK | Post-Repair Lean OK | Post-Repair Quote OK | Amudim >=2 Passing | Exact Shared Theorem | Aggadah False-Positive Rate | 3-Pass Cost / Amud | Projected 3,477 Halakhic Amudim |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `gemini_3_flash` (`low`) | 40.0% (6/15) | 93.3% (14/15) | 46.7% (7/15) | 93.3% (14/15) | 100.0% (15/15) | 5/5 | 3/5 | 0.0% (0/3) | $0.0108 | $37.40 |
| `claude_sonnet_5_5` | 100.0% (15/15) | 100.0% (15/15) | 100.0% (15/15) | 100.0% (15/15) | 100.0% (15/15) | 5/5 | 3/5 | 0.0% (0/3) | $0.0413 | $143.56 |

### Theorem Complexity and Semantic Audit

Inspecting all passing in-domain readings reveals a clear structural gap beyond raw pass rates:

| Model | Verified Claims | Universally Quantified (`∀`) | Multi-Clause / Cross-Shitta Contrast (`∧` or `≠`) | Mean Statement Length |
|---|---:|---:|---:|---:|
| `gemini_3_flash` (`low`) | 50 (across 14 passing readings) | 6 | 6 (12.0%) | 111.2 chars |
| `claude_sonnet_5_5` | 53 (across 15 passing readings) | 6 | 33 (62.3%) | 251.7 chars |

- Both models produced genuine universally quantified theorems (for example, `gemini_3_flash` proved 4 universal theorems on `Avodah Zarah 36a` via `intros ...; simp [actionLawful, ...]`, and `claude_sonnet_5_5` proved universal theorems on `Kiddushin 61a` and `Bava Kamma 25a`).
- `claude_sonnet_5_5` expressed 5.5x more multi-shitta contrasts inside single theorems (for example, contrasting `rShimon`, `chachamim`, and `rYosi` on `kolel` and `mosif` on `Keritot 14a`, and `rMeir` vs `rChaninaBenGamliel` on `Kiddushin 61a`), with zero duplicate claims and zero tactic failures.
- `gemini_3_flash` occasionally emitted near-duplicate claims (such as proving `= .full` and `== .full` on `Bava Kamma 25a`) and had one unresolved failure after 2 repairs (`Kiddushin 61a` sample 2: a `Bool.and_assoc` mismatch when closing an unfolded `tenaiValid` identity with `rfl`).

### Harness Diagnostics Caught During Calibration

1. **Bracketed citation formatting**: On the first run, `gemini_3_flash` copied the prompt's surrounding brackets (`[Bava Kamma 2a:1]`) into the `ref` JSON field, depressing its raw quote-check score from 15/15 to 2/15 despite verbatim Hebrew quotes. Stripping outer brackets in `tools/calibrate.py` and `tools/formalise.py` eliminated the artifact and saved unnecessary repair turns.
2. **Gateway TTFT under default thinking**: `gemini_3_flash` with default reasoning exceeded the 20s time-to-first-token timeout on multi-thousand-token Lean kernel prompts; `reasoning_effort=low` resolved this completely.
3. **Zero Aggadah hallucination**: Neither model emitted a single forced theorem on `Gittin 56a` (Kamtza uBar Kamtza) even when handed `Liability.lean` directly.

## Recommended Whole-Shas Scaling Options (5,349 amudim, ~3,477 halakhic)

All options use `gemini_3_flash` for Stage 1 routing across all 5,349 amudim ($13.29 projected at 100% calibration accuracy).

| Pipeline Option | Stage 1 Routing (5,349 amudim) | Stage 2 Formalization (3,477 halakhic amudim, 3-pass) | Projected Total (USD) | Best Fit |
|---|---:|---:|---:|---|
| Economy cascade (`gemini_3_flash` 3-pass + `claude_sonnet_5_5` fallback on ~7% failures) | $13.29 | ~$40.80 | **~$54** | Fast full-corpus coverage |
| Cross-family consensus (2x `gemini_3_flash` + 1x `claude_sonnet_5_5` per amud) | $13.29 | ~$72.80 | **~$86** | Recommended: eliminates single-model correlated errors |
| High-precision (`claude_sonnet_5_5` 3-pass) | $13.29 | $143.56 | **~$157** | Highest first-pass accuracy and cross-shitta contrast density |
