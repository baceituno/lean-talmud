import Talmud.Semantics.Liability
import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.FamilyStatus

/-! Layer 2 consensus-verified halakhic theorems for Tractate Ketubot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 40 | Verified theorems: 111 -/

namespace Talmud.Semantics.Corpus.Ketubot

namespace Daf_3b
open Talmud.Semantics.Authority

/-- [Ketubot 3b:6] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ותקנתא דרבנן מקמי שמדא לא עקרינן -/
theorem ketubot_3b_takkanah_not_uprooted_strict : actionLawful RepealReading.strictEntrenchment ⟨10, 10⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

/-- [Ketubot 3b:6] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): וליעקריה -/
theorem ketubot_3b_uproot_requires_strictly_greater_court : actionLawful RepealReading.rambam ⟨10, 10⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨5, 5⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

/-- [Ketubot 3b:7] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ואם מחמת האונס — מותר -/
theorem ketubot_3b_duress_suspension_lawful_even_strict : actionLawful RepealReading.strictEntrenchment ⟨10, 10⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.emergencySuspension = true ∧ hasLawfulBypass RepealReading.strictEntrenchment ⟨10, 10⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } = true := by decide +kernel

end Daf_3b

namespace Daf_5b
open Talmud.Semantics.Shabbat

/-- [Ketubot 5b:5] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הלכה כרבי שמעון דאמר דבר שאין מתכוין מותר -/
theorem ketubot_5b_davar_sheino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Ketubot 5b:6] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מקלקל הוא אצל הפתח -/
theorem ketubot_5b_mekalkel_rabbinic_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Ketubot 5b:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): במקלקל הלכה כרבי יהודה -/
theorem ketubot_5b_mekalkel_not_standard : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false := by decide +kernel

end Daf_5b

namespace Daf_6a
open Talmud.Semantics.Shabbat

/-- [Ketubot 6a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מודה רבי שמעון -/
theorem shimon_concedes_pesik_reisha : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Ketubot 6a:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): מקלקל בחבורה הוא -/
theorem mekalkel_rabbinic_only : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Ketubot 6a:5] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הלכה כרבי יהודה -/
theorem yehudah_shimon_differ_davar_sheino_mitkaven : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

end Daf_6a

namespace Daf_6b
open Talmud.Semantics.Shabbat

/-- [Ketubot 6b:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שאין מתכוין מותר -/
theorem rshimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Ketubot 6b:10] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מודה רבי שמעון -/
theorem rshimon_pesik_reisha_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Ketubot 6b:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): וחכמים מתירין -/
theorem yehudah_shimon_davar_sheino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Ketubot 6b:13] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אם לעשות לה פה — חייב -/
theorem intended_lancing_liable_both_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> rfl

end Daf_6b

namespace Daf_9a
open Talmud.Semantics.MetaRules

/-- [Ketubot 9a:2] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): ספק ספיקא הוא -/
theorem ketubot_9a_sfek_sfeika_permits : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Ketubot 9a:3] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): לא צריכא, באשת כהן -/
theorem ketubot_9a_kohen_wife_no_second_branch : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := false, independent := true } = false := by decide +kernel

/-- [Ketubot 9a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ספק באונס, ספק ברצון -/
theorem ketubot_9a_sfek_requires_independence : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.independent = true := by intro ⟨a, b, c⟩ h; cases a <;> cases b <;> cases c <;> simp_all [sfekSfeikaPermits]

end Daf_9a

namespace Daf_13b
open Talmud.Semantics.MetaRules

/-- [Ketubot 13b:3] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): דרוב כשרים אצלה -/
theorem rov_kesherim_permits_ruin_in_town : ∀ b : Bool, permittedByEvidence EvidenceRule.standardRov ⟨false, true, b⟩ = true := by decide

/-- [Ketubot 13b:3] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל לחורבה דדברא, דרוב פסולין אצלה -/
theorem rov_pesulin_does_not_permit_ruin_in_field : ∀ b : Bool, permittedByEvidence EvidenceRule.standardRov ⟨false, false, b⟩ = false := by decide

/-- [Ketubot 13b:11] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): פוסל אפילו ברוב כשרים -/
theorem kavua_stringent_despite_majority : ∀ a b : Bool, permittedByEvidence EvidenceRule.standardRov ⟨true, a, b⟩ = false := by decide

end Daf_13b

namespace Daf_14a
open Talmud.Semantics.MetaRules

/-- [Ketubot 14a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): עד דאיכא רוב כשרין אצלה -/
theorem ketubot_14a_rov_kesherin_required : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Ketubot 14a:2] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב פסולין אצלה -/
theorem ketubot_14a_rov_pesulin_blocks : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = true := by decide +kernel

/-- [Ketubot 14a:8] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הכא — תרי ספיקי -/
theorem ketubot_14a_sfek_sfeika_vs_single_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true ∧ sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := false, independent := true } = false := by decide +kernel

end Daf_14a

namespace Daf_14b
open Talmud.Semantics.MetaRules

/-- [Ketubot 14b:12] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אם רוב אנשי העיר משיאין לכהונה -/
theorem yochanan_ben_nuri_rov_permits : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

/-- [Ketubot 14b:13] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אפילו ברוב כשרים נמי פסיל -/
theorem kavua_blocks_rov_under_every_rule : ∀ r : EvidenceRule, permittedByEvidence r ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by intro r; cases r <;> rfl

end Daf_14b

namespace Daf_15a
open Talmud.Semantics.MetaRules

/-- [Ketubot 15a:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): כל קבוע כמחצה על מחצה דמי -/
theorem kavua_never_permitted_by_evidence : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Ketubot 15a:15] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): דאיכא תשעה ישראלים וגוי אחד ביניהם -/
theorem nine_one_fixed_still_stringent : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } = false := by decide +kernel

/-- [Ketubot 15a:3] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הולכין אחר רוב העיר -/
theorem rov_beats_karov_when_not_fixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

end Daf_15a

namespace Daf_15b
open Talmud.Semantics.MetaRules

/-- [Ketubot 15b:1] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אם רוב ישראל — ישראל -/
theorem ketubot_15b_rov_decides_nonfixed : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } : EvidenceCase) = false := by decide

/-- [Ketubot 15b:1] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אם רוב גוים — גוי -/
theorem ketubot_15b_rov_beats_karov : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide

/-- [Ketubot 15b:1] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מחצה על מחצה — ישראל -/
theorem ketubot_15b_fixed_place_stringent : ∀ r : EvidenceRule, permittedByEvidence r ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by intro r; cases r <;> rfl

end Daf_15b

namespace Daf_23a
open Talmud.Semantics.FamilyStatus

/-- [Ketubot 23a:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): והאי דקאמר ״נתקדשה״ — הוה ליה חד, ואין דבריו של אחד במקום שנים -/
theorem single_witness_kiddushin_void_two_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := false, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Ketubot 23a:3] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): תרוייהו באשת איש קמסהדי -/
theorem single_witness_get_invalid_two_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := false } = false ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

end Daf_23a

namespace Daf_30a
open Talmud.Semantics.Liability

/-- [Ketubot 30a:5] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=3/3): מתחייב בנפשו ופטור מן התשלומין -/
theorem capital_liability_exempts_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 30a:6] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פטור מן התשלומין -/
theorem capital_exempt_all_categories : ∀ c ∈ [TortCategory.keren, TortCategory.shen, TortCategory.regel, TortCategory.bor, TortCategory.esh, TortCategory.adam], computePayment ⟨c, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 30a:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הכל מודים בבא על הנדה שמשלם קנס -/
theorem noncapital_adam_pays_but_capital_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_30a

namespace Daf_30b
open Talmud.Semantics.Liability

/-- [Ketubot 30b:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=3/3): כרת שלי כמיתה שלכם -/
theorem capital_or_karet_exempts_from_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 30b:3] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): איכא בינייהו זר שאכל תרומה -/
theorem abaye_rava_capital_flag_changes_payment : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Ketubot 30b:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מודה רבי נחוניא בן הקנה בגונב חלבו של חבירו ואכלו -/
theorem prior_liability_without_simultaneous_capital_pays : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.exempt := by decide +kernel

end Daf_30b

namespace Daf_31a
open Talmud.Semantics.Liability

/-- [Ketubot 31a:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שכבר נתחייב בגנבה קודם שיבא לידי איסור חלב -/
theorem theft_before_prohibition_liable : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Ketubot 31a:5] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שהרי איסור שבת וגניבה באין כאחד -/
theorem simultaneous_shabbat_theft_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 31a:5] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מתיב רב ביבי בר אביי -/
theorem simultaneity_flips_payment_all_cases : allDomains.all (fun d => allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.adam, d, s, o, true⟩ == Payment.exempt && computePayment ⟨TortCategory.adam, d, s, o, false⟩ == Payment.fullFromBest))) = true := by decide +kernel

end Daf_31a

namespace Daf_33b
open Talmud.Semantics.Liability

/-- [Ketubot 33b:9] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=3/3): וחכמים פוטרין -/
theorem sages_exempt_when_simultaneous_capital : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 33b:13] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משום דקם ליה בדרבה מיניה -/
theorem kim_lei_bederabbah_flips_payment : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 33b:9] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): גנב וטבח בשבת -/
theorem all_property_torts_exempt_with_capital : propertyTorts.all (fun a => computePayment ⟨a, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ == Payment.exempt) = true := by decide +kernel

end Daf_33b

namespace Daf_34b
open Talmud.Semantics.Liability

/-- [Ketubot 34b:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מת ומשלם לית ליה -/
theorem capital_keren_muad_exempt : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 34b:9] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=3/3): ריש לקיש אמר פטור -/
theorem reish_lakish_capital_always_exempt : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 34b:9] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): רבי יוחנן אמר חייב -/
theorem capital_flag_flips_adam_payment : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_34b

namespace Daf_35a
open Talmud.Semantics.Liability

/-- [Ketubot 35a:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): חייבי מיתות שוגגין — כולי עלמא לא פליגי דפטורין -/
theorem capital_liability_exempts_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 35a:3] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מה מכה בהמה לא חילקת בו בין בשוגג בין במזיד -/
theorem adam_noncapital_always_pays_full : ∀ (d : Domain) (s : WarningStatus) (o : DamagedObject), computePayment ⟨TortCategory.adam, d, s, o, false⟩ = Payment.fullFromBest := by intro d s o; simp [computePayment]

/-- [Ketubot 35a:3] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): אף מכה אדם לא תחלוק בו בין בשוגג בין במזיד -/
theorem adam_capital_vs_noncapital_payment : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_35a

namespace Daf_35b
open Talmud.Semantics.Liability

/-- [Ketubot 35b:3] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): ומכה בהמה ישלמנה ומכה אדם יומת -/
theorem makeh_behemah_pays_makeh_adam_capital_exempt : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 35b:4] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): אף על גב דמיקטיל, משלם -/
theorem capital_case_exempt_in_general_rule : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

end Daf_35b

namespace Daf_36b
open Talmud.Semantics.Liability

/-- [Ketubot 36b:7] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): וכל המתחייב בנפשו אין משלם ממון -/
theorem capital_liability_exempts_all_payment : ∀ c : TortCategory, ∀ d : Domain, ∀ s : WarningStatus, ∀ o : DamagedObject, computePayment ⟨c, d, s, o, true⟩ = Payment.exempt := by intro c d s o; simp [computePayment]

/-- [Ketubot 36b:7] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): מפני שמתחייב בנפשו -/
theorem adam_capital_flag_changes_payment : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 36b:7] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שמיתתן בידי בית דין -/
theorem capital_exemption_overrides_keren_muad : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_36b

namespace Daf_37a
open Talmud.Semantics.Liability

/-- [Ketubot 37a:9] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): חדא במיתה וממון -/
theorem capital_overlap_exempts_all : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Ketubot 37a:8] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משום רשעה אחת אתה מחייבו -/
theorem one_wickedness_all_property_torts_exempt : propertyTorts.all (fun a => allDomains.all (fun d => allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨a, d, s, o, true⟩ == Payment.exempt)))) = true := by decide +kernel

/-- [Ketubot 37a:9] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משום דאיכא איבוד נשמה -/
theorem capital_flag_toggles_payment : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.Liability

/-- [Ketubot 37b:1] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): משום דחדא בגופיה וחדא בממוניה לא עבדינן -/
theorem capital_exempts_all_torts : ([TortCategory.keren, TortCategory.shen, TortCategory.regel, TortCategory.bor, TortCategory.esh, TortCategory.adam].all fun c => computePayment ⟨c, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ == Payment.exempt) = true := by decide +kernel

/-- [Ketubot 37b:2] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): אבל מיתה וממון, דחדא בגופיה וחדא בממוניה -/
theorem capital_flag_flips_payment : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Ketubot 37b:14] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): לא תשקול ממונא מיניה ותיפטריה -/
theorem capital_exempts_adam_every_context : (allDomains.all fun d => allStatuses.all fun s => allObjects.all fun o => computePayment ⟨TortCategory.adam, d, s, o, true⟩ == Payment.exempt) = true := by decide +kernel

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.Liability

/-- [Ketubot 38a:3] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): בין דרך ירידה לדרך עלייה -/
theorem ketubot_38a_capital_exempts_adam_everywhere : (allDomains.all fun d => allStatuses.all fun s => allObjects.all fun o => computePayment ⟨TortCategory.adam, d, s, o, true⟩ == Payment.exempt) = true := by decide +kernel

/-- [Ketubot 38a:4] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ולא עין ונפש תחת עין -/
theorem ketubot_38a_eye_and_life_no_payment : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Ketubot 38a:3] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בין שוגג למזיד -/
theorem ketubot_38a_adam_noncapital_pays_full : (allDomains.all fun d => allStatuses.all fun s => allObjects.all fun o => computePayment ⟨TortCategory.adam, d, s, o, false⟩ == Payment.fullFromBest) = true := by decide +kernel

end Daf_38a

namespace Daf_40a
open Talmud.Semantics.Deontic

/-- [Ketubot 40a:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ניתי עשה ונדחה לא תעשה -/
theorem ketubot_40a_aseh_docheh_milah_baTzaraat : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true := by decide +kernel

/-- [Ketubot 40a:3] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דלא אפשר לקיומיה לעשה -/
theorem ketubot_40a_milah_bitzaraat_cannot_fulfill_both : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } : OverrideCase) = true ∧ asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } : OverrideCase) = false := by decide +kernel

/-- [Ketubot 40a:3] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אבל הכא, אי אמרה דלא בעינא -/
theorem ketubot_40a_no_override_when_both_fulfillable : ∀ s : Severity, asehOverridesLav ({ simultaneous := true, canFulfillBoth := true, lavSeverity := s } : OverrideCase) = false := by intro s; cases s <;> rfl

end Daf_40a

namespace Daf_41a
open Talmud.Semantics.Liability

/-- [Ketubot 41a:10] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מה בין תם למועד, שהתם משלם חצי נזק מגופו, ומועד משלם נזק שלם מן העלייה -/
theorem tam_half_body_muad_full_best : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Ketubot 41a:9] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=3/3): חדא בתם וחדא במועד -/
theorem tam_muad_always_differ : (allDomains.all fun d => allObjects.all fun o => computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ != computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩) = true := by decide +kernel

/-- [Ketubot 41a:6] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ובדין הוא דמשלם כוליה, ורחמנא הוא דחייס עלויה -/
theorem tam_pays_half_not_full : (allDomains.all fun d => allObjects.all fun o => computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ == Payment.halfFromBody && computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ != Payment.fullFromBest) = true := by decide +kernel

end Daf_41a

namespace Daf_41b
open Talmud.Semantics.Liability

/-- [Ketubot 41b:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): תם משלם חצי כופר -/
theorem keren_tam_pays_half : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Ketubot 41b:2] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מאי לאו, בתם! לא, במועד -/
theorem keren_muad_pays_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Ketubot 41b:6] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פלגא ניזקא קנסא -/
theorem keren_tam_muad_always_differ : allDomains.all (fun d => allObjects.all (fun o => computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ != computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩)) = true := by decide +kernel

end Daf_41b

namespace Daf_46b
open Talmud.Semantics.FamilyStatus

/-- [Ketubot 46b:2] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): האב זכאי בבתו בקידושיה בכסף -/
theorem kesef_kiddushin_valid_hillel : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Ketubot 46b:2] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בקידושיה בכסף, בשטר, ובביאה -/
theorem shtar_and_biah_kiddushin_valid_all_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide +kernel

/-- [Ketubot 46b:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): איתקוש הוויות להדדי -/
theorem shtar_biah_hekesh_equivalent : ∀ (s : KiddushinShitta) (w c : Bool) (b : RelationBarrier), evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := w, womanConsents := c, barrier := b } = evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := w, womanConsents := c, barrier := b } := by intro s w c b; cases s <;> cases w <;> cases c <;> cases b <;> rfl

end Daf_46b

namespace Daf_56b
open Talmud.Semantics.Status

/-- [Ketubot 56b:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): כל המתנה על מה שכתוב בתורה — תנאו בטל -/
theorem ketubot_56b_against_torah_void : tenaiValid TenaiShitta.rMeir (⟨true,true,true,true,false⟩ : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel (⟨true,true,true,true,false⟩ : TenaiForm) = false := by decide +kernel

/-- [Ketubot 56b:6] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אלמא קסבר תנאו בטל, ואית לה -/
theorem ketubot_56b_condition_void_act_stands : conditionalActHolds TenaiShitta.rMeir (⟨true,true,true,true,false⟩ : TenaiForm) false = true := by decide +kernel

/-- [Ketubot 56b:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא בדרבנן — תנאו קיים?! -/
theorem ketubot_56b_rabbinic_condition_would_bind : conditionalActHolds TenaiShitta.rMeir (⟨true,true,true,true,true⟩ : TenaiForm) false = false := by decide +kernel

end Daf_56b

namespace Daf_59a
open Talmud.Semantics.Status

/-- [Ketubot 59a:7] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): יפר, שמא יגרשנה ותהא אסורה לחזור -/
theorem hafarah_prospective_vs_hatarah_retroactive : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Ketubot 59a:7] (mishnah, kernel=Status, app_votes=2/3, stmt_votes=1/3): אינו צריך להפר -/
theorem hafarah_no_violation_after_cancel : ∀ c a : Nat, c ≤ a → violatesVow CancelMode.hafarah c a = false := by intro c a h; show decide (a < c) = false; exact decide_eq_false (Nat.not_lt.mpr h)

end Daf_59a

namespace Daf_71b
open Talmud.Semantics.Status

/-- [Ketubot 71b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רב הונא אמר: הבעל מיפר, רב אדא בר אהבה אמר: אין הבעל מיפר -/
theorem ketubot_71b_huna_vs_ada_hafarah : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

/-- [Ketubot 71b:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): יפר, לפי שאין מאכילין לאדם דבר האסור לו -/
theorem ketubot_71b_hafarah_prospective_not_hatarah : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_71b

namespace Daf_72b
open Talmud.Semantics.Status

/-- [Ketubot 72b:8] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): המקדש את האשה על מנת שאין עליה נדרים, ונמצאו עליה נדרים — אינה מקודשת -/
theorem kiddushin_vows_condition_unmet_not_betrothed : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Ketubot 72b:9] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאין בה מומין ונמצאו בה מומין — אינה מקודשת -/
theorem kiddushin_mumin_undoubled_condition_shittot : tenaiValid TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

end Daf_72b

namespace Daf_73a
open Talmud.Semantics.Status

/-- [Ketubot 73a:1] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): אין אדם עושה בעילתו בעילת זנות -/
theorem ketubot73a_void_condition_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨true, true, false, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Ketubot 73a:6] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): קידשה על תנאי וכנסה סתם -/
theorem ketubot73a_tenai_shitta_split : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

end Daf_73a

namespace Daf_73b
open Talmud.Semantics.Status

/-- [Ketubot 73b:3] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): ונמצאו עליה נדרים — אינה מקודשת -/
theorem ketubot_73b_conditional_kiddushin_vows_found : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Ketubot 73b:13] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): רצה האב מקודשת, לא רצה האב אינה מקודשת -/
theorem ketubot_73b_father_consent_condition : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ false = false := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.Status

/-- [Ketubot 74a:7] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): דלא אפשר לקיומיה על ידי שליח -/
theorem unachievable_condition_act_stands : ∀ (s : TenaiShitta) (c : Bool), conditionalActHolds s ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := false, notAgainstTorah := true } : TenaiForm) c = true := by intro s c; cases s <;> cases c <;> decide

/-- [Ketubot 74a:6] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מתנאי בני גד ובני ראובן -/
theorem undoubled_condition_meir_vs_chanina : tenaiValid TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Ketubot 74a:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוי תנאיה תנאה -/
theorem valid_condition_follows_condMet : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) true = true := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.Status

/-- [Ketubot 74b:2] (beraita, kernel=Status, app_votes=3/3, stmt_votes=3/3): חכם עוקר את הנדר מעיקרו -/
theorem ketubot_74b_hatarah_retroactive : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Ketubot 74b:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): ורופא אינו מרפא אלא מכאן ולהבא -/
theorem ketubot_74b_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Ketubot 74b:2] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): מה בין חכם לרופא -/
theorem ketubot_74b_sage_vs_doctor_differ : ∃ a : Nat, violatesVow CancelMode.hatarah 2 a ≠ violatesVow CancelMode.hafarah 2 a := by exact ⟨1, by decide +kernel⟩

end Daf_74b

namespace Daf_82a
open Talmud.Semantics.FamilyStatus

/-- [Ketubot 82a:4] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): ההוא גברא דנפלה ליה יבמה במתא מחסיא -/
theorem ketubot_82a_yevamah_falls_requires_yibbum_or_chalitzah : Talmud.Semantics.FamilyStatus.evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = Talmud.Semantics.FamilyStatus.YibbumVerdict.yibbumOrChalitzahRequired ∧ Talmud.Semantics.FamilyStatus.evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = Talmud.Semantics.FamilyStatus.YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Ketubot 82a:12] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): לומר שמגרשה בגט ומחזירה -/
theorem ketubot_82a_get_requires_all_conditions : Talmud.Semantics.FamilyStatus.getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ Talmud.Semantics.FamilyStatus.getValid { writtenLishmah := true, husbandWilling := false, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = false := by decide +kernel

end Daf_82a

namespace Daf_83a
open Talmud.Semantics.Status

/-- [Ketubot 83a:3] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכל המתנה על מה שכתוב בתורה — תנאו בטל -/
theorem against_torah_condition_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → tenaiValid s t = false := by intro s t h; cases s <;> simp [tenaiValid, h]

/-- [Ketubot 83a:3] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכל המתנה על מה שכתוב בתורה — תנאו בטל -/
theorem against_torah_condition_void_act_stands : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → conditionalActHolds s t false = true := by intro s t h; have hv : tenaiValid s t = false := (by cases s <;> simp [tenaiValid, h]); simp [conditionalActHolds, hv]

end Daf_83a

namespace Daf_83b
open Talmud.Semantics.Status

/-- [Ketubot 83b:15] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מתנה על מה שכתוב בתורה -/
theorem ketubot83b_against_torah_condition_invalid : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false := by decide +kernel

/-- [Ketubot 83b:15] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אם מתה יירשנה -/
theorem ketubot83b_void_condition_act_stands : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := false } : TenaiForm) false = true := by decide +kernel

/-- [Ketubot 83b:15] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): ורב סבר: תנאו קיים -/
theorem ketubot83b_valid_condition_binds : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) true = true := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.Status

/-- [Ketubot 84a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): המתנה על מה שכתוב בתורה — תנאו בטל -/
theorem ketubot_84a_against_torah_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → tenaiValid s t = false := by intro s t h; simp [tenaiValid, h]

/-- [Ketubot 84a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): המתנה על מה שכתוב בתורה — תנאו בטל -/
theorem ketubot_84a_against_torah_act_stands : ∀ (s : TenaiShitta) (t : TenaiForm) (c : Bool), t.notAgainstTorah = false → conditionalActHolds s t c = true := by intro s t c h; have h2 : tenaiValid s t = false := (by simp [tenaiValid, h]); simp [conditionalActHolds, h2]

/-- [Ketubot 84a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא בדרבנן תנאו קיים -/
theorem ketubot_84a_valid_condition_binds : ∀ (t : TenaiForm), t.achievable = true → t.notAgainstTorah = true → conditionalActHolds TenaiShitta.rChaninaBenGamliel t false = false := by intro t h1 h2; simp [conditionalActHolds, tenaiValid, h1, h2]

end Daf_84a

namespace Daf_86b
open Talmud.Semantics.FamilyStatus

/-- [Ketubot 86b:2] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): הרי זה גיטיך, ולא תתגרשי בו אלא לאחר שלשים יום -/
theorem get_placed_without_wife_domain_delivery_invalid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Ketubot 86b:4] (terutz, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): אדרבה, מגורשת, מדרב נחמן -/
theorem get_delivered_all_conditions_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Ketubot 86b:3] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אינה מגורשת, מדרב ושמואל -/
theorem get_not_delivered_differs_from_delivered : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } ≠ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } := by decide +kernel

end Daf_86b

namespace Daf_102b
open Talmud.Semantics.FamilyStatus

/-- [Ketubot 102b:8] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אין כותבין שטרי אירוסין ונשואין אלא מדעת שניהם -/
theorem shtar_without_consent_void : ∀ s : Talmud.Semantics.FamilyStatus.KiddushinShitta, Talmud.Semantics.FamilyStatus.evaluateKiddushin s { mode := Talmud.Semantics.FamilyStatus.KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := false, barrier := Talmud.Semantics.FamilyStatus.RelationBarrier.none } = Talmud.Semantics.FamilyStatus.KiddushinOutcome.void := by intro s; cases s <;> decide

/-- [Ketubot 102b:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הא מדעת שניהם כותבין -/
theorem shtar_with_consent_valid : ∀ s : Talmud.Semantics.FamilyStatus.KiddushinShitta, Talmud.Semantics.FamilyStatus.evaluateKiddushin s { mode := Talmud.Semantics.FamilyStatus.KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := Talmud.Semantics.FamilyStatus.RelationBarrier.none } = Talmud.Semantics.FamilyStatus.KiddushinOutcome.validPermitted := by intro s; cases s <;> decide

/-- [Ketubot 102b:9] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רב פפא ורב שרביא אמרי: אינה מקודשת -/
theorem rav_papa_no_consent_not_mekudeshet : ∀ m : Talmud.Semantics.FamilyStatus.KiddushinMode, Talmud.Semantics.FamilyStatus.evaluateKiddushin Talmud.Semantics.FamilyStatus.KiddushinShitta.beitHillel { mode := m, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := false, barrier := Talmud.Semantics.FamilyStatus.RelationBarrier.none } = Talmud.Semantics.FamilyStatus.KiddushinOutcome.void := by intro m; cases m <;> decide

end Daf_102b

end Talmud.Semantics.Corpus.Ketubot
