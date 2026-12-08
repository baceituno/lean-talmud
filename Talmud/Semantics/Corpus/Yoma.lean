import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Yoma.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 7 | Verified theorems: 21 -/

namespace Talmud.Semantics.Corpus.Yoma

namespace Daf_13a
open Talmud.Semantics.Status

/-- [Yoma 13a:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): ודילמא לא מייתא -/
theorem yoma13a_get_void_if_condition_unmet : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Yoma 13a:8] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי לא מיתה — מיגרשא לה -/
theorem yoma13a_get_takes_effect_if_condition_met : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ true = true := by decide +kernel

/-- [Yoma 13a:9] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולא חדא מינייהו -/
theorem yoma13a_undoubled_condition_dispute : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

end Daf_13a

namespace Daf_13b
open Talmud.Semantics.Status

/-- [Yoma 13b:1] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שתמות חברתיך -/
theorem yoma_13b_get_on_condition_death_of_rival : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Yoma 13b:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שאכנס אני לבית הכנסת -/
theorem yoma_13b_complementary_conditions_one_get_stands : ∀ a : Bool, (conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) a || conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) (!a)) = true ∧ (conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) a && conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) (!a)) = false := by decide +kernel

end Daf_13b

namespace Daf_55b
open Talmud.Semantics.Status

/-- [Yoma 55b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה לית ליה ברירה -/
theorem yoma55b_no_bereirah_torah_level : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Yoma 55b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה לית ליה ברירה -/
theorem yoma55b_bereirah_dispute_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

/-- [Yoma 55b:6] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הלוקח יין מבין הכותיים -/
theorem yoma55b_rabbinic_bereirah_split : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_55b

namespace Daf_56b
open Talmud.Semantics.Status

/-- [Yoma 56b:1] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אלמא אין ברירה -/
theorem ein_bereirah_torah_fails_rabbinic_works : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Yoma 56b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואמר להם: לכשיבקע -/
theorem meir_yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Yoma 56b:6] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): למזרח ומערב נמי אין ברירה -/
theorem never_bereirah_fails_rabbinic_unlike_ein : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_56b

namespace Daf_73b
open Talmud.Semantics.Deontic

/-- [Yoma 73b:17] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מודה ריש לקיש שאסור מדרבנן -/
theorem yoma_73b_half_shiur_rabbinic_tier : Severity.permitted.rank < Severity.rabbinic.rank ∧ Severity.rabbinic.rank < Severity.torahSimple.rank := by decide +kernel

/-- [Yoma 73b:19] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מושבע ועומד מהר סיני הוא -/
theorem yoma_73b_plain_oath_on_prohibited_fails : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true := by decide +kernel

/-- [Yoma 73b:18] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי שמעון פוטר -/
theorem yoma_73b_rshimon_vs_chachamim_kolel : prohibitionTakesEffect .rShimon .torahSimple .torahSimple .kolel = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true := by decide +kernel

/-- [Yoma 73b:20] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אי אתה מוצא אלא במפרש חצי שיעור -/
theorem yoma_73b_reish_lakish_half_shiur_oath_permitted_base : prohibitionTakesEffect .rShimon .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .chachamim .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .rYosi .permitted .torahSimple .plain = true := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.Deontic

/-- [Yoma 74a:7] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי יוחנן אמר: אסור מן התורה, ריש לקיש אמר: מותר מן התורה -/
theorem yoma_74a_half_shiur_dispute : Severity.rank Severity.torahSimple > Severity.rank Severity.permitted ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

/-- [Yoma 74a:5] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא אמרו אלא בכחצי שיעור, אבל כשיעור — ענוש כרת -/
theorem yoma_74a_issur_below_karet : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yoma 74a:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מדרבנן, וקרא — אסמכתא בעלמא -/
theorem yoma_74a_rabbinic_asmachta_tier : Severity.rank Severity.permitted < Severity.rank Severity.rabbinic ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple := by decide +kernel

end Daf_74a

namespace Daf_84b
open Talmud.Semantics.MetaRules

/-- [Yoma 84b:13] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל קבוע כמחצה על מחצה דמי -/
theorem yoma_84b_kavua_half_on_half : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Yoma 84b:14] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש — מרובא פריש -/
theorem yoma_84b_parush_rov_standard : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true := by decide +kernel

/-- [Yoma 84b:15] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): תשעה גוים וישראל אחד באותה חצר -/
theorem yoma_84b_same_courtyard_kavua : permittedByEvidence EvidenceRule.standardRov ⟨true, false, false⟩ = false := by decide +kernel

end Daf_84b

end Talmud.Semantics.Corpus.Yoma
