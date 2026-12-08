import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Eruvin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 9 | Verified theorems: 27 -/

namespace Talmud.Semantics.Corpus.Eruvin

namespace Daf_36b
open Talmud.Semantics.Status

/-- [Eruvin 36b:3] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): מתנה אדם על עירובו -/
theorem eruvin_36b_mishnah_valid_condition : tenaiValid TenaiShitta.rMeir (⟨true, true, true, true, true⟩ : TenaiForm) = true ∧ conditionalActHolds TenaiShitta.rMeir (⟨true, true, true, true, true⟩ : TenaiForm) false = false := by decide +kernel

/-- [Eruvin 36b:10] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): דאין ברירה, למזרח למערב — נמי אין ברירה -/
theorem eruvin_36b_no_bereirah_fails_everywhere : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Eruvin 36b:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): דהא שמעינן ליה לרבי יהודה דלית ליה ברירה -/
theorem eruvin_36b_bereirah_dispute_rabbinic : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_36b

namespace Daf_37a
open Talmud.Semantics.Status

/-- [Eruvin 37a:1] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרין -/
theorem eruvin_37a_meir_vs_rabbis_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 37a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): איזהו שירצה כהן יקריב עולה -/
theorem eruvin_37a_yosi_bereirah_objection : bereirahValid BereirahShitta.einBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Eruvin 37a:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): התם — כשהתנו -/
theorem eruvin_37a_rabbah_when_stipulated : tenaiValid TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } = true ∧ conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.Status

/-- [Eruvin 37b:14] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): מאן דאית ליה ברירה, לא שנא בדאורייתא, לא שנא בדרבנן — אית ליה -/
theorem eruvin_37b_yesh_bereirah_both_levels : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 37b:14] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): ומאן דלית ליה ברירה, לא שנא בדאורייתא ולא שנא בדרבנן — לית ליה -/
theorem eruvin_37b_never_bereirah_both_levels : bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Eruvin 37b:13] (terutz, kernel=Status, app_votes=3/3, stmt_votes=3/3): דילמא כי לית ליה לרבי שמעון ברירה — בדאורייתא, אבל בדרבנן — אית ליה -/
theorem eruvin_37b_ein_bereirah_torah_only : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 37b:9] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): מאן האי תנא דאפילו בדרבנן לית ליה ברירה -/
theorem eruvin_37b_rabbinic_bereirah_distinguishes_shittot : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.Status

/-- [Eruvin 38a:1] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ונמצא שותה טבלים למפרע -/
theorem eruvin_38a_bereirah_torah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Eruvin 38a:11] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ורבנן ספוקי מספקא להו -/
theorem eruvin_38a_bereirah_dispute_differs : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

/-- [Eruvin 38a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): מערב אדם שני עירובין -/
theorem eruvin_38a_rabbinic_bereirah_works : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_38a

namespace Daf_39a
open Talmud.Semantics.Status

/-- [Eruvin 39a:8] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): מערב אדם שני עירובין -/
theorem eruvin_39a_bereirah_dispute_rabbinic : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Eruvin 39a:8] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): ולא הודו לו חכמים -/
theorem eruvin_39a_ein_bereirah_rabbinic_only : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Eruvin 39a:9] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): מתנה אדם על הכלכלה ביום טוב ראשון -/
theorem eruvin_39a_tenai_basket_dispute : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨false, false, false, true, true⟩ false = true := by decide +kernel

end Daf_39a

namespace Daf_39b
open Talmud.Semantics.Status

/-- [Eruvin 39b:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אם היום חול ולמחר קדש — תהא זו תרומה על זו -/
theorem eruvin_39b_basket_condition_valid : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Eruvin 39b:6] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואם היום קדש — אין בדברי כלום -/
theorem eruvin_39b_basket_condition_outcomes : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) true = true := by decide +kernel

end Daf_39b

namespace Daf_64b
open Talmud.Semantics.Status

/-- [Eruvin 64b:11] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): ולמדנו שאין מפירין נדרים לא רכוב ולא מהלך ולא עומד, אלא יושב -/
theorem hatarah_never_violates_eruvin_64b : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Eruvin 64b:9] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): בא אחד לישאל על נדרו -/
theorem hatarah_vs_hafarah_timeline_eruvin_64b : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

/-- [Eruvin 64b:10] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): והתיר לו נדרו -/
theorem hafarah_prospective_after_cancel_eruvin_64b : ∀ c a : Nat, c ≤ a → violatesVow CancelMode.hafarah c a = false := by intro c a h; show decide (a < c) = false; exact decide_eq_false (by omega)

end Daf_64b

namespace Daf_71b
open Talmud.Semantics.Status

/-- [Eruvin 71b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): רבי אליעזר בן תדאי סבר: אין ברירה, ורבנן סברי: יש ברירה -/
theorem eruvin_71b_bereirah_dispute : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 71b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ורבנן סברי: יש ברירה -/
theorem eruvin_71b_rabbanan_bereirah_everywhere : ∀ l : LawLevel, bereirahValid BereirahShitta.yeshBereirah l = true := by intro l; cases l <;> rfl

/-- [Eruvin 71b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי אליעזר בן תדאי סבר: אין ברירה -/
theorem eruvin_71b_never_implies_ein : ∀ l : LawLevel, bereirahValid BereirahShitta.neverBereirah l = true → bereirahValid BereirahShitta.einBereirah l = true := by intro l h; simp [bereirahValid] at h

end Daf_71b

namespace Daf_82a
open Talmud.Semantics.Status

/-- [Eruvin 82a:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה אין ברירה -/
theorem eruvin_82a_no_bereirah_even_rabbinic : ∀ lvl : LawLevel, bereirahValid BereirahShitta.neverBereirah lvl = false := by intro l; cases l <;> rfl

/-- [Eruvin 82a:13] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): דאי יש ברירה — תיגלי מילתא למפרע -/
theorem eruvin_82a_yesh_bereirah_would_apply_rabbinic : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 82a:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): שמעת מינה אין ברירה, דאי יש ברירה -/
theorem eruvin_82a_yesh_vs_never_bereirah_differ : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

end Daf_82a

end Talmud.Semantics.Corpus.Eruvin
