import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Kiddushin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 14 | Verified theorems: 41 -/

namespace Talmud.Semantics.Corpus.Kiddushin

namespace Daf_19b
open Talmud.Semantics.Status

/-- [Kiddushin 19b:12] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכל המתנה על מה שכתוב בתורה – תנאו בטל -/
theorem torah_against_condition_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → tenaiValid s t = false := by intro s t h; cases s <;> simp [tenaiValid, h]

/-- [Kiddushin 19b:12] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): מפני שהתנה על מה שכתוב בתורה -/
theorem torah_against_condition_act_stands : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → conditionalActHolds s t false = true := by intro s t h; have h2 : tenaiValid s t = false := (by cases s <;> simp [tenaiValid, h]); simp [conditionalActHolds, h2]

/-- [Kiddushin 19b:13] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זו מקודשת, ותנאו בטל -/
theorem shaar_kesut_veonah_condition_void : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true false) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (TenaiForm.mk true true true true false) false = true := by decide +kernel

end Daf_19b

namespace Daf_49b
open Talmud.Semantics.Status

/-- [Kiddushin 49b:11] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאני כהן -/
theorem kohen_found_levi_not_betrothed : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 49b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ודברים שבלב אינם דברים -/
theorem unspoken_condition_act_stands : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) c = true := by decide +kernel

/-- [Kiddushin 49b:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוי דברים שבלב -/
theorem unspoken_condition_shitta_split : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_49b

namespace Daf_50a
open Talmud.Semantics.Status

/-- [Kiddushin 50a:16] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאין עליה נדרים, ונמצאו עליה נדרים – אינה מקודשת -/
theorem kiddushin_nedarim_condition_unmet : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ = true := by decide +kernel

/-- [Kiddushin 50a:17] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאין עליה מומין ונמצאו בה מומין – אינה מקודשת -/
theorem kiddushin_mumin_condition_tracks_fact : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true := by decide +kernel

/-- [Kiddushin 50a:12] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ״הרי היא במקום פלוני״ וקדשה במקום אחר – הרי זו מקודשת -/
theorem kiddushin_hare_hi_bemakom_act_stands : tenaiValid TenaiShitta.rMeir ⟨false, false, false, true, true⟩ = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨false, false, false, true, true⟩ false = true := by decide +kernel

end Daf_50a

namespace Daf_60a
open Talmud.Semantics.Status

/-- [Kiddushin 60a:12] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתן לה בתוך שלשים – מקודשת, ואם לאו – אינה מקודשת -/
theorem kid60a_unfulfilled_condition_no_kiddushin : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ true = true := by decide +kernel

/-- [Kiddushin 60a:14] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מקיים תנאה ואזיל -/
theorem kid60a_rav_huna_vehu_yiten_is_condition : tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 60a:13] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שיש לי מאתים זוז -/
theorem kid60a_existing_condition_met_holds_all_shittot : ∀ s : TenaiShitta, conditionalActHolds s ⟨true, true, true, true, true⟩ true = true := by intro s; cases s <;> decide +kernel

end Daf_60a

namespace Daf_60b
open Talmud.Semantics.Status

/-- [Kiddushin 60b:4] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): לאחר לא תנשא עד שתתן -/
theorem kid60b_unmet_valid_condition_blocks_act : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 60b:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתנה – אין זקוקה ליבם, לא נתנה – זקוקה ליבם -/
theorem kid60b_condition_met_or_unmet_rMeir : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) true = true ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 60b:17] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואם הראה בבקעה – אינה מקודשת -/
theorem kid60b_valid_condition_act_iff_met : ∀ (s : TenaiShitta) (t : TenaiForm) (c : Bool), tenaiValid s t = true → conditionalActHolds s t c = c := by intro s t c h; simp [conditionalActHolds, h]

end Daf_60b

namespace Daf_61a
open Talmud.Semantics.Status

/-- [Kiddushin 61a:9] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): כל תנאי שאינו כתנאי בני גד ובני ראובן -/
theorem rMeir_requires_doubled : tenaiValid TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Kiddushin 61a:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): צריך הדבר לאומרו -/
theorem rMeir_valid_implies_rChanina_valid : ∀ t : TenaiForm, tenaiValid TenaiShitta.rMeir t = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t h; rcases t with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [tenaiValid]

/-- [Kiddushin 61a:11] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): לאו לתנאי כפול הוא דאתא -/
theorem undoubled_condition_void_for_rMeir : conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_61a

namespace Daf_61b
open Talmud.Semantics.Status

/-- [Kiddushin 61b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): ורבי חנינא בן גמליאל אמר -/
theorem kiddushin_61b_doubling_dispute : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Kiddushin 61b:4] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): כפילו גרם לו -/
theorem kiddushin_61b_doubled_condition_effect : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true := by decide +kernel

/-- [Kiddushin 61b:6] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): כפילה לשאר נכסים הוא דקמהני -/
theorem kiddushin_61b_meir_valid_implies_chanina_valid : ∀ t : TenaiForm, tenaiValid TenaiShitta.rMeir t = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t; rcases t with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Daf_61b

namespace Daf_62a
open Talmud.Semantics.Status

/-- [Kiddushin 62a:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): בשלמא לרבי חנינא בן גמליאל -/
theorem undoubled_condition_meir_vs_chanina : tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true ∧ tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false := by decide +kernel

/-- [Kiddushin 62a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): בשלמא לרבי מאיר, היינו דכתיב -/
theorem failed_undoubled_condition_act_outcome : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 62a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוא יתחטא בו ביום השלישי -/
theorem full_condition_valid_both : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ = true := by decide +kernel

end Daf_62a

namespace Daf_63a
open Talmud.Semantics.Status

/-- [Kiddushin 63a:7] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): דבר עליה לשלטון ועשה עמה כפועל – מקודשת, ואם לאו – אינה מקודשת -/
theorem kiddushin_63a_al_menat_shilton : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, true, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 63a:14] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): רצה האב – מקודשת, ואם לאו – אינה מקודשת -/
theorem kiddushin_63a_al_menat_father_wills : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ c = c := by decide +kernel

/-- [Kiddushin 63a:6] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי עקיבא אומר: יפר, שמא תעדיף עליו יתר מן הראוי לו -/
theorem kiddushin_63a_akiva_hafarah_prospective : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

end Daf_63a

namespace Daf_73a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 73a:8] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב כשרים אצלה -/
theorem shetuki_rov_kosher : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

/-- [Kiddushin 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל קבוע כמחצה על מחצה דמי -/
theorem kavua_not_permitted : ∀ r : EvidenceRule, permittedByEvidence r ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by intro r; cases r <;> rfl

/-- [Kiddushin 73a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש – מרובא פריש -/
theorem rov_beats_karov_nonfixed : ∀ n : Bool, permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := n } : EvidenceCase) = true := by intro n; cases n <;> rfl

end Daf_73a

namespace Daf_75a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 75a:9] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוי ספק ספיקא, וספק ספיקא לקולא -/
theorem kiddushin_75a_sfek_sfeika_almanat_isa : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Kiddushin 75a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): משום דרוב כשרים אצלה -/
theorem kiddushin_75a_rov_kesherim_permits : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

/-- [Kiddushin 75a:18] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל הכא דרוב פסולים אצלה -/
theorem kiddushin_75a_rov_pesulim_stringent : permittedByEvidence EvidenceRule.standardRov ⟨false, false, true⟩ = false ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, false, true⟩ = true := by decide +kernel

end Daf_75a

namespace Daf_77b
open Talmud.Semantics.Deontic

/-- [Kiddushin 77b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האי תנא איסור חל על איסור לית ליה -/
theorem rava_mosif_not_plain_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Kiddushin 77b:10] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבי שמעון אומר: האוכל נבילה ביום הכפורים – פטור -/
theorem rshimon_vs_chachamim_yom_kippur_neveilah : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true := by decide +kernel

/-- [Kiddushin 77b:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אלמנה אסורה לכהן גדול ושריא לכהן הדיוט -/
theorem permitted_first_then_prohibition_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_77b

namespace Daf_78a
open Talmud.Semantics.Deontic

/-- [Kiddushin 78a:2] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כהן גדול באלמנה לוקה שתים -/
theorem kohen_gadol_almana_two_prohibitions_take_effect : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect s Severity.torahSimple Severity.permitted LayerMechanism.batAchat = false := by intro s; cases s <;> decide

/-- [Kiddushin 78a:6] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): וקרא אסמכתא בעלמא -/
theorem chalutza_rabbinic_below_torah_lav : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.permitted < Severity.rank Severity.rabbinic := by decide

end Daf_78a

namespace Daf_80a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 80a:7] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא וחזקה – רובא עדיף -/
theorem rabbanan_rov_over_chazaka_child_dough : Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false := by decide +kernel

/-- [Kiddushin 80a:9] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אם רוב שרצים – טמאה -/
theorem sheratzim_frogs_rov_determines_status : (Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false) ∧ (Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true) := by decide +kernel

/-- [Kiddushin 80a:7] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מיעוטא כמאן דליתיה דמי -/
theorem minority_ignored_when_not_fixed : ∀ c : Talmud.Semantics.MetaRules.EvidenceCase, c.isFixedPlace = false → Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [Talmud.Semantics.MetaRules.permittedByEvidence, h]

end Daf_80a

end Talmud.Semantics.Corpus.Kiddushin
