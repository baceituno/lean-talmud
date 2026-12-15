# lean-talmud

**Author:** [Bernard Aceituno](https://github.com/baceituno)

The entire Babylonian Talmud (all 37 tractates, 5,349 amudim, 81,793 segments) formalized in Lean 4, alongside the complete canonical indices of the Mishnah (63 tractates) and Tanakh (39 books), so that a proof checker can verify structural completeness, cross-reference integrity, dialectical structure, and formal halakhic reasoning directly in its kernel.

Inspired by [lexifina/lean-us-law](https://github.com/lexifina/lean-us-law) and its [Godel](https://github.com/lexifina/lean-us-law/tree/main/Godel) formalization.

Every theorem in this repository compiles under Lean 4.36.0 (`decide +kernel` or direct kernel proof) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**.

## By the numbers

| Corpus / Layer | Verified Count | Lean Module |
|---|---:|---|
| Babylonian Talmud tractates (all 6 Sedarim) | 37 | `Talmud/Bavli/All.lean` |
| Non-empty amudim | 5,349 | `Talmud/Bavli/All.lean` |
| Primary Hebrew/Aramaic segments | 81,793 | `Talmud/Bavli/All.lean` |
| Words in primary text (William Davidson Edition) | 1,855,550 | `Talmud/Bavli/All.lean` |
| Indexed Mishnah tractates (525 chapters, 4,192 mishnayot) | 63 | `Talmud/Index/Mishnah.lean` |
| Indexed Tanakh books (929 chapters, 23,206 verses) | 39 | `Talmud/Index/Tanakh.lean` |
| Kernel-proved valid cross-references | 55,548 | `Talmud/Refs/All.lean` |
| Kernel-proved dangling cross-references | 52 | `Talmud/Refs/` & `Talmud/Faults/` |
| Pinned `תיקו` (open unresolved questions) | 318 | `Talmud/Dialectics/All.lean` |
| Pinned `תיובתא` (explicit formal refutations) | 308 | `Talmud/Dialectics/All.lean` |
| Closed Layer 2 semantic kernels | 14 | `Talmud/Semantics/` |
| Routed into the 14 formal kernels (out of 5,349 amudim) | 4,952 (92.6%) | `data/layer2/routing_v2.jsonl` |
| Whole-Shas Layer 2 consensus amudim / theorems (35 tractates) | 1,095 / 3,184 | `Talmud/Semantics/Corpus/All.lean` |
| Total Lean 4 files / kernel-verified theorems | 216 / 3,977 | `Talmud.lean` |

Full tractate-by-tractate tables are in [REPORT.md](REPORT.md) (Layer 1), [CALIBRATION.md](CALIBRATION.md) (Stage 2 calibration), and [LAYER2_REPORT.md](LAYER2_REPORT.md) (whole-Shas Layer 2 formalization), with machine-readable outputs in [data/](data/).

## Architecture

A whole-corpus legal formalization has to stay honest about what the proof checker proves versus what remains text-level classification. `lean-talmud` separates the work into two strict layers:

### Layer 1: Whole-Bavli structure, citations, dialectics, and faults (all 37 tractates)

1. **Canonical Coordinate System (`Talmud/Kernel/Basic.lean`, `Talmud/Kernel/Structure.lean`)**: Finite decidable types for all 37 Bavli tractates, 63 Mishnah tractates, and 39 Tanakh books. Subdivision tables are compiled into pre-balanced binary search trees (`NatTree`) so coordinate validity (`BavliLoc.validIn`, `MishnahLoc.validIn`, `TanakhLoc.validIn`) reduces in O(log n) steps inside Lean's kernel.
2. **All 37 Tractates (`Talmud/Bavli/*.lean`)**: Exact per-amud segment counts, span bounds, and word totals for every tractate from Berakhot to Niddah, with kernel theorems proving `shape.consistent = true` and exact pagination gap lists (`shape.gapsInSpan`).
3. **Cross-Reference Proofs (`Talmud/Refs/*.lean`)**: Every exact segment-, mishnah-, and verse-level primary link from Sefaria's link graph across all 37 tractates:
   - 24,062 Mesorat HaShas parallel sugya links (`mesoratHashas`)
   - 23,371 Tanakh scriptural citations (`tanakhQuote`)
   - 4,854 Mishnah citations (`mishnahQuote`)
   - 2,390 structural Mishnah-in-Talmud links (`mishnahInTalmud`)
   - 871 other Bavli-to-Bavli links (`bavliLink`)
   - Every valid reference is kernel-proved valid (`refsAllValid ... = true`), and every out-of-bounds reference is kernel-proved invalid (`Ref.valid ... = false`). Chapter-level citations (1,015) and non-Bavli Talmud links such as Yerushalmi and Minor Tractates (7,983) are tracked separately without fabricating missing coordinates.
4. **Dialectical Audit (`Talmud/Dialectics/*.lean`)**: Scans all 81,793 segments (HTML and niqqud stripped) for canonical Aramaic and Hebrew dialectical markers: 2,391 Mishnah openings, 2,097 Gemara transitions, 3,656 Beraitot, 3,572 formal objections (`kushya`), 1,556 resolutions (`terutz`), 1,811 disputes (`machloket`), 1,245 halakhic rulings (`halakha`), 7,313 prooftexts, 308 formal refutations (`teyuvta`), and 318 open unresolved questions (`teiku`). Every `teiku` and `teyuvta` coordinate is pinned and proved to sit inside a valid segment.
5. **Faults and Structural Anomalies (`Talmud/Faults/*.lean`)**: 681 kernel-checked faults and open dialectical gaps across all 37 tractates, with every coordinate verified by `Fault.locOk`.

### Highlights discovered across all 37 tractates

- **Pagination anomalies proved in the kernel**: Out of all 37 tractates, exactly one has an empty amud inside its folio span (**Nazir 33b**, `amudIdx = 65`), and exactly one does not begin on daf 2a (**Tamid**, starting at **25b**, `amudIdx = 49`).
- **52 kernel-proved dangling citations in Sefaria's link graph**:
  - 11 Masoretic-vs-KJV versification mismatches in Exodus 20 (links pointing to `Exodus 20:24` and `Exodus 20:26`, whereas the Masoretic chapter ends at verse 23, e.g. Berakhot 6a:13 and Nazir 45a:10).
  - 41 genuine out-of-bounds citations, including `Berakhot 63b:12 -> Jeremiah 1:36` (chapter 1 has 19 verses), `Pesachim 96a:22 -> Numbers 9:46` (chapter 9 has 23 verses), `Megillah 10b:28 -> Esther 8:20` (chapter 8 has 17 verses), and `Beitzah 8a:8 -> Mishnah Bikkurim 4:9` (chapter 4 has 5 mishnayot).
- **Single unmapped Mishnah across all 37 Bavli tractates**: After expanding multi-mishnah ranges (`ch:m1-m2`), every Mishnah across all 37 Bavli-covered tractates maps into Bavli except **Mishnah Tamid 3:9**.
- **Concentration of dialectical tension**: Chullin (29) and Menachot (28) lead Shas in unresolved `תיקו` questions; Shabbat leads in formal objections (`kushya`, 263); Temurah leads Shas in decisive refutations (`תיובתא`, 26) despite being only 65 amudim long.

### Layer 2: Closed, string-free semantic kernels (`Talmud/Semantics/`)

Following `Godel/Kernel`, Layer 2 encodes disputed halakhic opinions (Tannaitic, Amoraic, and Rishonic shittot) as explicit type parameters rather than picking a single reading, and proves consistency, independence, and separation theorems directly via `decide +kernel`:

| Kernel | Verified Anchor Sugyot | Key Kernel-Proved Theorems |
|---|---|---|
| `Semantics/Liability.lean` | `Sugyot/BavaKamma2a.lean` (Bava Kamma 2a–6a, 15b, 22b; Ketubot 30a) | `lo_harei_zeh_keharei_zeh` (feature independence of all property tort archetypes), `shen_regel_same_payments`, `rav_covers_adam`, `shmuel_omits_adam`, `kim_lei_overrides_all_torts` |
| `Semantics/Deontic.lean` | `Sugyot/Keritot14a.lean` (Keritot 14a, Yevamot 3b–8a & 32a, Chullin 100b) | `plain_never_layers`, `bat_achat_always_layers`, `nevelah_on_yom_kippur_witness`, `three_way_tannaitic_separation` (R. Shimon vs. R. Yosi vs. Chachamim), `aseh_blocked_by_karet_or_double` |
| `Semantics/Authority.lean` | `Sugyot/BeitDinLoophole.lean` (Eduyot 1:5, Avodah Zarah 36a, Gittin 36b, Yevamot 89b–90b) | `rambam_repeal_iff` (necessary and sufficient conditions for repealing an entrenched decree), `no_permanent_torah_repeal`, `shemen_shel_nochrim_lawful_all_readings`, `prozbul_lawful_via_hefker`, `rambam_vs_raavad_on_lapsed_reason`, `every_norm_has_temporary_or_passive_bypass` |
| `Semantics/Status.lean` | `Sugyot/Gittin74a.lean` (Kiddushin 61a, Gittin 25a & 74a, Beitzah 38a, Nedarim 77a) | `rMeir_vs_rChanina_tenai_kaful`, `impossible_tenai_void_all_shittot`, `bereirah_torah_vs_rabbinic`, `hatarah_retroactive_vs_hafarah_prospective` |
| `Semantics/MetaRules.lean` | `Sugyot/DayoAndRov.lean` (Bava Kamma 25a, Bava Batra 23b, Ketubot 9a & 15a) | `rTarfon_vs_chachamim_dayo`, `rov_overrides_karov`, `kavua_overrides_both_rov_and_karov`, `sfek_sfeika_requires_independence` |
| `Semantics/Mitzvot.lean` | `Sugyot/HalakhaFoundations.lean` (Makkot 23b, Kiddushin 29a, Deut 6:4) | `taryag_partition` (248 + 365 = 613), `shema_anchor_valid`, `mitzvahObligates` (time-bound, Land, Temple, Kohen exemptions) |
| `Semantics/Shabbat.lean` | `Sugyot/HalakhaFoundations.lean` (Shabbat 2a, 73a, Yoma 85b, Eruvin) | `exactly_thirty_nine_melachot`, `pikuach_nefesh_overrides_shabbat`, `carry_private_to_public_torah_liable`, `eruv_permits_karmelit_carry` |
| `Semantics/Kashrut.lean` | `Sugyot/HalakhaFoundations.lean` (Chullin 59a, 98a, 104b, 113a) | `plain_water_is_kosher_pareve`, `mammal_needs_both_signs`, `fish_fins_and_scales`, `poultry_milk_shittot_separation`, `bitul_shishim` |
| `Semantics/BerachotAndTefillah.lean` | `Sugyot/HalakhaFoundations.lean` (Berakhot 35a, 44a, Megillah 23b) | `water_blessing_depends_on_thirst`, `bread_hamotzi_birkat_hamazon`, `kaddish_requires_minyan` |
| `Semantics/Moed.lean` | `Sugyot/HalakhaFoundations.lean` (Pesachim, Yoma, Sukkah 2a, Shabbat 21b) | `yom_kippur_forbids_all_five`, `chanukah_total_lights_both_schools` (36 lights), `sukkah_height_bounds` |
| `Semantics/FamilyStatus.lean` | `Sugyot/HalakhaFoundations.lean` (Kiddushin 2a, 68a, Gittin 24a, Yevamot, Niddah) | `kiddushin_karet_void_lavim_valid`, `get_must_be_lishmah`, `yibbum_blocked_by_ervah`, `mikveh_forty_seah` |
| `Semantics/CivilLaw.lean` | `Sugyot/HalakhaFoundations.lean` (Bava Metzia 49b, 93a, 95a, Sanhedrin 17a) | `bealav_imo_exempts_borrower`, `onaah_sixth_thresholds`, `sanhedrin_unanimous_guilty_acquits` |
| `Semantics/TempleAndPurity.lean` | `Sugyot/HalakhaFoundations.lean` (Zevachim, Pesachim 14a, Orlah, Sheviit) | `tumah_depth_lattice`, `pigul_causes_karet`, `orlah_first_three_years_forbidden` |
| `Semantics/EthicsAndNoahide.lean` | `Sugyot/HalakhaFoundations.lean` (Sanhedrin 56a, 74a, Ketubot 50a) | `all_seven_noahide_laws`, `three_cardinal_sins_always_martyrdom`, `lashon_hara_vs_toeles` |

## Whole-Talmud Layer 2 execution (`Talmud/Semantics/Corpus/`)

Following calibration ([CALIBRATION.md](CALIBRATION.md)), the 14-kernel high-precision Layer 2 pipeline (`tools/run_layer2.py` + `tools/run_layer2_v2.py` + `tools/emit_layer2_lean.py`) ran across all 5,349 non-empty amudim of all 37 tractates ([LAYER2_REPORT.md](LAYER2_REPORT.md)):

1. **Stage 1 routing (`gemini_3_flash`, `reasoning_effort=low`)**: Classified all 5,349/5,349 amudim (0 errors, $10.21 combined across v1 and v2) into **4,952 in-kernel candidate amudim (92.6% of Bavli)** across all 14 closed kernels (`TempleAndPurity`: 1,143, `CivilLaw`: 620, `Status`: 444, `FamilyStatus`: 439, `Shabbat`: 426, `Moed`: 337, `Liability`: 283, `MetaRules`: 263, `Authority`: 224, `Kashrut`: 217, `BerachotAndTefillah`: 212, `Deontic`: 206, `Mitzvot`: 82, `EthicsAndNoahide`: 56), leaving only 56 `OtherHalakha` (1.0%) and 341 `Aggadah` (6.4%).
2. **Stage 2 high-precision 3-pass formalization (`claude_sonnet_5_5`)**: Completed all **14,856 independent readings** (0 API errors, $127.34 formalization; $137.55 combined v1 + v2) with **99.54% first-pass** and **99.99% post-repair** Lean 4.36.0 compilation and verbatim Hebrew/Aramaic quotation provenance.
3. **Consensus emission (`Talmud/Semantics/Corpus/`)**: Produced **1,095 consensus-verified amudim** (904 unanimous 3/3, 191 majority 2/3) and **3,184 compiled Lean 4 theorems across 35/37 Bavli tractates** (including 552 universally quantified `∀` theorems and 938 exact multi-reading matches), led by `Shabbat` (505 theorems), `TempleAndPurity` (488), `Liability` (314), `Status` (307), `FamilyStatus` (300), and `Deontic` (298). All 434 Lean build targets pass `./tools/audit.sh` with zero `sorry` and zero custom axioms.

## Build and audit

Requirements: Lean 4.36.0 (`elan`) and Python 3.10+ (only needed to re-ingest from Sefaria or regenerate modules).

```bash
# Run the full zero-sorry audit, compile all 434 Lean targets, and inspect axioms
./tools/audit.sh

# Re-ingest all 37 Bavli tractates, 63 Mishnah tractates, and 39 Tanakh books from Sefaria
python3 tools/ingest_sefaria.py

# Deterministically regenerate all Layer 1 Lean corpus modules, data tables, and REPORT.md
python3 tools/generate_lean.py

# Deterministically regenerate Layer 2 Corpus Lean modules and LAYER2_REPORT.md from data/layer2/
python3 tools/emit_layer2_lean.py
```

## Sources and limits

- Primary texts, subdivision shapes, and canonical cross-references come from [Sefaria](https://www.sefaria.org) (William Davidson Edition - Vocalized Aramaic, CC-BY-NC / open API).
- Layer 1 proofs verify structural consistency, coordinate bounds, cross-reference resolution, and valid placement of dialectical markers and faults against Sefaria's canonical edition. They do not claim to settle textual variants between manuscripts (such as Munich 95 vs. Vilna).
- Layer 2 semantic theorems prove exact consequences of the explicit formal models in `Talmud/Semantics/`. Competing halakhic opinions are modeled as parameters so that divergence between authorities is checked rather than hidden.

## Explorer Web App and Research Paper

- **Web Explorer (`web/`):** Static Vercel-ready dashboard (`vercel.json` included) covering the Overview, 63-tractate Atlas, 3,184-theorem Layer 2 Explorer, and client-side corpus search fallback when hosted statically (for live Lean 4.36.0 statement execution, point `api/verify` at the backend server). To deploy on Vercel, import this repository and set the Root Directory to `web`.
- **ICML Paper (`paper/`):** Complete ICML 2026 LaTeX source (`main.tex`, `framework.tex`, `experiments.tex`, `appendix.tex`, `references.bib`, `generate_figures.py`, vector figures) and compiled PDF (`paper/Formalizing_the_Babylonian_Talmud_ICML.pdf`).

