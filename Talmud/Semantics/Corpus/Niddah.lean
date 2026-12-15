import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Kashrut
import Talmud.Semantics.FamilyStatus
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Niddah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 19 | Verified theorems: 53 -/

namespace Talmud.Semantics.Corpus.Niddah

namespace Daf_3b
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 3b:13] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): טהרות הראשונות טמאות -/
theorem niddah_3b_sheretz_av_makes_terumah_rishon : transmitTumah TumahLevel.av PurityTarget.terumahFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon := by decide +kernel

/-- [Niddah 3b:13] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): טהרות הראשונות טהורות -/
theorem niddah_3b_tumah_gradient_terumah_vs_chullin : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Niddah 3b:16] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הוא טמא, וכולן טהורין -/
theorem niddah_3b_person_vessel_not_from_rishon : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon := by decide +kernel

end Daf_3b

namespace Daf_7a
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 7a:5] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ושלישי טהור בחולין -/
theorem shlishi_pure_for_chullin_but_revii_for_kodesh : transmitTumah TumahLevel.shlishi PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

/-- [Niddah 7a:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וטמאין לתרומה -/
theorem sheni_pure_chullin_impure_terumah : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Niddah 7a:6] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כל שודאי מטמא חולין -/
theorem chullin_defiling_implies_terumah_defiling : ([TumahLevel.aviAvot, TumahLevel.av, TumahLevel.rishon, TumahLevel.sheni, TumahLevel.shlishi, TumahLevel.revii, TumahLevel.tahor] : List TumahLevel).all (fun s => transmitTumah s PurityTarget.chullinFood == TumahLevel.tahor || transmitTumah s PurityTarget.terumahFood != TumahLevel.tahor) = true := by decide +kernel

end Daf_7a

namespace Daf_15b
open Talmud.Semantics.MetaRules

/-- [Niddah 15b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק ראתה ספק לא ראתה, ואם תמצא לומר ראתה — אימא טבלה -/
theorem niddah_15b_double_doubt_permits : sfekSfeikaPermits ({ doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } : DoubleDoubt) = true := by decide +kernel

/-- [Niddah 15b:7] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל ודאי ראתה — מי יימר דטבלה -/
theorem niddah_15b_certain_seeing_not_permitted : sfekSfeikaPermits ({ doubt1HasPermittedBranch := false, doubt2HasPermittedBranch := true, independent := true } : DoubleDoubt) = false := by decide +kernel

/-- [Niddah 15b:10] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem niddah_15b_dependent_doubts_no_permit : ∀ d : DoubleDoubt, d.independent = false → sfekSfeikaPermits d = false := by intro d h; simp [sfekSfeikaPermits, h]

end Daf_15b

namespace Daf_18a
open Talmud.Semantics.MetaRules

/-- [Niddah 18a:10] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ולקח מאחת מהן ואינו יודע מאיזה מהן לקח — ספקו אסור -/
theorem niddah_18a_nine_shops_fixed_source_forbidden : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } = false := by decide +kernel

/-- [Niddah 18a:11] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ובנמצא — הלך אחר הרוב -/
theorem niddah_18a_found_follows_majority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Niddah 18a:14] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ובנמצא — הלך אחר הרוב! -/
theorem niddah_18a_nonfixed_standardRov_equals_majority : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_18a

namespace Daf_18b
open Talmud.Semantics.MetaRules

/-- [Niddah 18b:2] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב נשים -/
theorem niddah_18b_follow_rov_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Niddah 18b:11] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): רובא עדיף -/
theorem niddah_18b_rov_beats_competing_source : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_18b

namespace Daf_29a
open Talmud.Semantics.MetaRules

/-- [Niddah 29a:18] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב נשים, ורוב נשים ולד מעליא ילדן -/
theorem niddah_29a_rov_nashim_permits : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide

/-- [Niddah 29a:23] (terutz, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): וזו הואיל ולא טנפה — אתרע לה רובא -/
theorem niddah_29a_rov_undermined_not_permitted : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false := by decide

/-- [Niddah 29a:22] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב בהמות, ורוב בהמות ולד מעליא ילדן -/
theorem niddah_29a_rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_29a

namespace Daf_32a
open Talmud.Semantics.MetaRules

/-- [Niddah 32a:4] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): זיל בתר רובא דקטנים -/
theorem niddah_32a_follow_rov_of_minors : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Niddah 32a:4] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ורוב קטנות לאו אילוניות נינהו -/
theorem niddah_32a_rov_nonfixed_permits : ∀ c : EvidenceCase, c.isFixedPlace = false → c.majorityPermitted = true → permittedByEvidence EvidenceRule.standardRov c = true := by intro c h1 h2; simp [permittedByEvidence, h1, h2]

/-- [Niddah 32a:4] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ורוב קטנים לאו סריסים נינהו -/
theorem niddah_32a_rov_differs_from_karov_priority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

end Daf_32a

namespace Daf_33a
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 33a:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לומר לך שאינו מטמא אלא אוכלין ומשקין -/
theorem light_tumah_only_food_and_drink : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni := by decide +kernel

/-- [Niddah 33a:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה היא מטמאה אדם וכלי חרס, אף הוא מטמא אדם וכלי חרס -/
theorem bo_el_niddah_av_defiles_person_and_vessel : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel ≠ TumahLevel.tahor := by decide +kernel

/-- [Niddah 33a:10] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): טומאה קלה משמע -/
theorem light_tumah_never_defiles_person_or_vessel : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.revii PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_33a

namespace Daf_33b
open Talmud.Semantics.MetaRules

/-- [Niddah 33b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): והוי ספק ספיקא, ואספק ספיקא לא שרפינן תרומה -/
theorem niddah_33b_sfek_sfeika_permits : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Niddah 33b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק השלימתו ירוק, ספק לא השלימתו -/
theorem niddah_33b_sfek_sfeika_needs_both_branches : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.doubt1HasPermittedBranch = true ∧ d.doubt2HasPermittedBranch = true := by intro d h; cases d with | mk a b c => cases a <;> cases b <;> cases c <;> simp_all [sfekSfeikaPermits]

end Daf_33b

namespace Daf_40b
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 40b:2] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem olah_wrong_time_intent_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Niddah 40b:2] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem olah_wrong_place_intent_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Niddah 40b:2] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem olah_both_intents_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_40b

namespace Daf_44a
open Talmud.Semantics.FamilyStatus

/-- [Niddah 44a:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אמר רחמנא, והא אית ליה -/
theorem newborn_son_exempts_from_yibbum : evaluateYibbum { husbandDiedChildless := false, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.notSubject := by decide +kernel

/-- [Niddah 44a:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אחים שהיה להם ישיבה אחת בעולם -/
theorem brothers_cohabiting_in_world_required_for_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := false, wifeIsErvahToBrother := false } = YibbumVerdict.notSubject := by decide +kernel

end Daf_44a

namespace Daf_44b
open Talmud.Semantics.FamilyStatus

/-- [Niddah 44b:9] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בת שלש שנים ויום אחד — מתקדשת בביאה -/
theorem niddah_44b_biah_kiddushin_valid : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide

/-- [Niddah 44b:9] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואם בא עליה יבם — קנאה -/
theorem niddah_44b_yavam_yibbum_required : evaluateYibbum ({ husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } : YibbumCase) = YibbumVerdict.yibbumOrChalitzahRequired := by decide

/-- [Niddah 44b:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בא עליה אחד מכל העריות האמורות בתורה -/
theorem niddah_44b_ervah_biah_void : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> decide

end Daf_44b

namespace Daf_46b
open Talmud.Semantics.Status

/-- [Niddah 46b:9] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): יתומה שנדרה — בעלה מפר לה -/
theorem orphan_vow_husband_hafarah_after : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Niddah 46b:12] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): בעלה מפר לה כל שעה ושעה -/
theorem hafarah_each_moment_cuts_off : ∀ t : Nat, t < 5 → violatesVow CancelMode.hafarah t t = false := by decide +kernel

/-- [Niddah 46b:13] (kushya, kernel=Status, app_votes=2/3, stmt_votes=2/3): אין בעל מפר בקודמין -/
theorem hafarah_not_retroactive_unlike_hatarah : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_46b

namespace Daf_50a
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 50a:12] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): ונשמר — למעוטי הפקר -/
theorem hefker_exempt_from_maaser : ∀ p : ProduceCase, p.ownedNotOwnerlessHefker = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Niddah 50a:12] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): וגידולו מן הארץ — למעוטי כמהים ופטריות -/
theorem not_grown_from_ground_exempt_from_maaser : ∀ p : ProduceCase, p.grownFromGround = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Niddah 50a:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): לקיטתו כאחד, ומכניסו לקיום — לא קתני -/
theorem edible_guarded_ground_produce_obligated : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true := by decide +kernel

end Daf_50a

namespace Daf_51b
open Talmud.Semantics.Kashrut

/-- [Niddah 51b:13] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל שיש לו קשקשת — יש לו סנפיר -/
theorem scales_imply_fins_kosher_iff_scales : ∀ s : FishSigns, (s.hasScales = true → s.hasFins = true) → (fishSpeciesKosher s = true ↔ s.hasScales = true) := by intro s h; rcases s with ⟨a, b⟩; cases a <;> cases b <;> simp_all [fishSpeciesKosher]

/-- [Niddah 51b:14] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): יש שיש לו סנפיר ואין לו קשקשת — דג טמא -/
theorem fins_without_scales_not_kosher : evaluateFoodKosher ⟨FoodKind.fish, ⟨false, false⟩, ⟨true, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Niddah 51b:14] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל שיש לו קשקשת — דג טהור -/
theorem fins_and_scales_fish_kosher : evaluateFoodKosher ⟨FoodKind.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = DietaryStatus.kosherPareve := by decide +kernel

end Daf_51b

namespace Daf_59b
open Talmud.Semantics.MetaRules

/-- [Niddah 59b:8] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): אבל בספק ספקא לא מטמא -/
theorem niddah_59b_sfek_sfeika_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true := by decide +kernel

/-- [Niddah 59b:12] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): כי קאמר רבי מאיר בחד ספקא -/
theorem niddah_59b_single_doubt_not_sfek_sfeika : sfekSfeikaPermits ⟨true, false, true⟩ = false := by decide +kernel

/-- [Niddah 59b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ורבי יוסי בחד ספקא מטהר, בספק ספקא מיבעיא -/
theorem niddah_59b_sfek_sfeika_requires_first_branch : ∀ a b c : Bool, sfekSfeikaPermits ⟨a, b, c⟩ = true → a = true := by decide +kernel

end Daf_59b

namespace Daf_66b
open Talmud.Semantics.FamilyStatus

/-- [Niddah 66b:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ונמצא לה עצם חוצץ בין שיניה, והצריכה רבי טבילה אחרת -/
theorem niddah_66b_bone_between_teeth_invalid : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := false, completeImmersion := true } = false := by decide +kernel

/-- [Niddah 66b:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): טבלה ועלתה, ונמצא עליה דבר חוצץ -/
theorem niddah_66b_chatzitzah_invalidates_any_immersion : ∀ m : MikvehCase, m.freeOfChatzitzah = false → mikvehValid m = false := by intro m h; simp [mikvehValid, h]

/-- [Niddah 66b:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): והצריכה רבי טבילה אחרת -/
theorem niddah_66b_second_immersion_without_barrier_valid : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := true, completeImmersion := true } = true := by decide +kernel

end Daf_66b

namespace Daf_67b
open Talmud.Semantics.FamilyStatus

/-- [Niddah 67b:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): רובו המקפיד עליו — חוצץ -/
theorem chatzitzah_invalidates_immersion : ∀ m : MikvehCase, m.freeOfChatzitzah = false → mikvehValid m = false := by intro m h; unfold mikvehValid; simp [h]

/-- [Niddah 67b:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רובו ואינו מקפיד עליו — אינו חוצץ -/
theorem no_chatzitzah_valid_mikveh : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := true, completeImmersion := true } = true := by decide +kernel

end Daf_67b

namespace Daf_71b
open Talmud.Semantics.TempleAndPurity

/-- [Niddah 71b:8] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): טבול יום תחילה לקדש, לטמא שנים ולפסול אחד -/
theorem tevul_yom_kodesh_two_defile_one_disqualify : transmitTumah TumahLevel.rishon PurityTarget.kodeshFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

/-- [Niddah 71b:7] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חולין שנעשו על טהרת הקדש לאו כקדש דמו -/
theorem chullin_not_like_kodesh_at_sheni : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood ≠ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood := by decide +kernel

/-- [Niddah 71b:5] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בית שמאי אומרים: אף כטמא מת -/
theorem shammai_hillel_kodesh_met_contact_differ : transmitTumah TumahLevel.av PurityTarget.kodeshFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.aviAvot PurityTarget.kodeshFood = TumahLevel.av ∧ transmitTumah TumahLevel.av PurityTarget.kodeshFood ≠ transmitTumah TumahLevel.aviAvot PurityTarget.kodeshFood := by decide +kernel

end Daf_71b

end Talmud.Semantics.Corpus.Niddah
