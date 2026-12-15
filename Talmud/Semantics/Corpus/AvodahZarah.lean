import Talmud.Semantics.Authority
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.TempleAndPurity
import Talmud.Semantics.EthicsAndNoahide

/-! Layer 2 consensus-verified halakhic theorems for Tractate Avodah Zarah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 25 | Verified theorems: 72 -/

namespace Talmud.Semantics.Corpus.AvodahZarah

namespace Daf_5b
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 5b:10] (memra, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=2/3): מנין למחוסר אבר דאסור לבני נח -/
theorem limb_from_living_animal_is_noahide_law : NoahideLaw.limbFromLivingAnimal ∈ allNoahideLaws ∧ allNoahideLaws.length = 7 := by decide +kernel

/-- [Avodah Zarah 5b:10] (memra, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=2/3): הבא בהמה שחיין ראשי אברים שלה -/
theorem limb_law_is_prohibition_not_positive : isPositiveNoahideLaw NoahideLaw.limbFromLivingAnimal = false ∧ isPositiveNoahideLaw NoahideLaw.courtsOfJustice = true := by decide +kernel

end Daf_5b

namespace Daf_6a
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 6a:14] (machloket, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ולפני עור לא תתן מכשל -/
theorem az_6a_lifnei_iver_forbidden_act_never_permitted : ∀ b : Bool, evaluateLifneiIver true b ≠ EnablingVerdict.permitted := by decide +kernel

/-- [Avodah Zarah 6a:15] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): דאית ליה בהמה לדידיה -/
theorem az_6a_own_animal_removes_torah_lifnei_iver : evaluateLifneiIver true true ≠ EnablingVerdict.prohibitedTorahLifneiIver ∧ evaluateLifneiIver true false = EnablingVerdict.prohibitedTorahLifneiIver := by decide +kernel

/-- [Avodah Zarah 6a:16] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): וכי אית ליה לא עבר משום -/
theorem az_6a_independent_access_still_rabbinic_prohibition : evaluateLifneiIver true true = EnablingVerdict.prohibitedRabbinicMesayea := by decide +kernel

end Daf_6a

namespace Daf_6b
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 6b:1] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ולפני עור לא תתן מכשל -/
theorem az6b_lifnei_iver_limb_noahide : evaluateLifneiIver true false ≠ EnablingVerdict.permitted ∧ NoahideLaw.limbFromLivingAnimal ∈ allNoahideLaws := by decide +kernel

/-- [Avodah Zarah 6b:1] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=3/3): דכי לא יהבינן ליה, שקלי איהו -/
theorem az6b_kushya_can_take_himself : evaluateLifneiIver true true = EnablingVerdict.prohibitedRabbinicMesayea ∧ evaluateLifneiIver true true ≠ EnablingVerdict.prohibitedTorahLifneiIver := by decide +kernel

/-- [Avodah Zarah 6b:2] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): דקאי בתרי עברי נהרא -/
theorem az6b_terutz_two_banks_of_river : evaluateLifneiIver true false = EnablingVerdict.prohibitedTorahLifneiIver := by decide +kernel

end Daf_6b

namespace Daf_7a
open Talmud.Semantics.Authority

/-- [Avodah Zarah 7a:10] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אם היה אחד מהם גדול מחבירו בחכמה ובמנין -/
theorem az7a_greater_in_both : CourtRank.strictlyGreater ⟨5, 7⟩ ⟨3, 4⟩ = true := by decide +kernel

/-- [Avodah Zarah 7a:10] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ואם לאו — הלך אחר המחמיר -/
theorem az7a_greater_in_one_only_not_enough : CourtRank.strictlyGreater ⟨5, 3⟩ ⟨3, 3⟩ = false ∧ CourtRank.strictlyGreater ⟨3, 5⟩ ⟨3, 3⟩ = false := by decide +kernel

/-- [Avodah Zarah 7a:10] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): בשל תורה הלך אחר המחמיר, בשל סופרים הלך אחר המיקל -/
theorem az7a_torah_vs_rabbinic_repeal : actionLawful RepealReading.rambam ⟨5, 5⟩ ⟨NormSource.torah, ⟨3, 3⟩, true, true, true, false⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨5, 5⟩ ⟨NormSource.rabbinicGezeirah, ⟨3, 3⟩, true, true, true, false⟩ CourtAction.permanentRepeal = true := by decide +kernel

end Daf_7a

namespace Daf_12b
open Talmud.Semantics.Shabbat

/-- [Avodah Zarah 12b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הבולע נימא של מים — מותר להחם לו חמין בשבת -/
theorem leech_swallow_heating_required : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Avodah Zarah 12b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והתיר רבי נחמיה להחם לו חמין בשבת -/
theorem heating_water_liable_without_danger_but_not_with : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Avodah Zarah 12b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ומעשה באחד שבלע נימא של מים -/
theorem pikuach_nefesh_overrides_all_intents : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

end Daf_12b

namespace Daf_15b
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 15b:12] (memra, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=1/3): כך אסור למכור לישראל החשוד למכור לגוי -/
theorem az15b_sell_to_suspected_reseller_forbidden : evaluateLifneiIver true false = EnablingVerdict.prohibitedTorahLifneiIver ∧ evaluateLifneiIver true false ≠ EnablingVerdict.permitted := by decide +kernel

/-- [Avodah Zarah 15b:13] (memra, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=2/3): אסור למכור ללסטים ישראל -/
theorem az15b_sell_to_jewish_robber_never_permitted : ∀ b : Bool, evaluateLifneiIver true b ≠ EnablingVerdict.permitted := by decide +kernel

end Daf_15b

namespace Daf_27b
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 27b:10] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ולא שימות בהם -/
theorem az27b_vechai_bahem_private : evaluatePikuachNefesh CoercedTransgression.otherTorahProhibition (CoercionContext.mk false false false) = PikuachNefeshVerdict.violateAndLive := by decide +kernel

/-- [Avodah Zarah 27b:11] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): הני מילי בצינעא, אבל בפרהסיא — לא -/
theorem az27b_public_requires_martyrdom : evaluatePikuachNefesh CoercedTransgression.otherTorahProhibition (CoercionContext.mk true false false) = PikuachNefeshVerdict.giveLifeMartyrdom ∧ evaluatePikuachNefesh CoercedTransgression.otherTorahProhibition (CoercionContext.mk false false false) = PikuachNefeshVerdict.violateAndLive := by decide +kernel

/-- [Avodah Zarah 27b:11] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ולא תחללו את שם קדשי -/
theorem az27b_idolatry_public_martyrdom : evaluatePikuachNefesh CoercedTransgression.idolatry (CoercionContext.mk true false false) = PikuachNefeshVerdict.giveLifeMartyrdom := by decide +kernel

end Daf_27b

namespace Daf_28a
open Talmud.Semantics.Shabbat

/-- [Avodah Zarah 28a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): גב היד וגב הרגל הרי הן כמכה של חלל, ומחללין עליהן את השבת -/
theorem az28a_gav_yad_pikuach_overrides : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

/-- [Avodah Zarah 28a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כל מכה שצריכה אומד, מחללין עליה את השבת -/
theorem az28a_makka_tzricha_omed_both_shittot : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Avodah Zarah 28a:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): האי פדעתא סכנתא היא -/
theorem az28a_pidata_danger_changes_verdict : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_28a

namespace Daf_28b
open Talmud.Semantics.Shabbat

/-- [Avodah Zarah 28b:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): עין שמרדה מותר לכוחלה בשבת -/
theorem eye_treatment_shabbat_pikuach : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Avodah Zarah 28b:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אפילו מישחק בשבת ואתויי דרך רשות הרבים — מותר -/
theorem carry_public_domain_for_eye_treatment : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid true true false true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Avodah Zarah 28b:10] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לכולי עלמא שרי -/
theorem eye_treatment_permitted_all_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.einahTzrichahLegufah true = ShabbatVerdict.requiredPikuachNefesh := by intro s; cases s <;> rfl

end Daf_28b

namespace Daf_34b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 34b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מפני שרוב עגלים של אותה עיר נשחטין לעבודה זרה -/
theorem unaki_majority_slaughtered_forbidden : permittedByEvidence EvidenceRule.standardRov ⟨false, false, true⟩ = false := by decide +kernel

/-- [Avodah Zarah 34b:8] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה מיעוטא דמיעוטא -/
theorem minority_of_minority_majority_permitted : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true := by decide +kernel

/-- [Avodah Zarah 34b:7] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אי אמרת רוב -/
theorem rov_decides_unless_karov_priority : ∀ m n : Bool, permittedByEvidence EvidenceRule.standardRov ⟨false, m, n⟩ = m ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, m, n⟩ = n := by decide +kernel

end Daf_34b

namespace Daf_35b
open Talmud.Semantics.Authority

/-- [Avodah Zarah 35b:9] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): רבי ובית דינו התירו השמן -/
theorem rabbi_court_repeals_oil_decree : actionLawful RepealReading.rambam ⟨6,6⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment ⟨6,6⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 35b:15] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): פת לא הותרה בבית דין -/
theorem bread_not_repealed_by_equal_court : actionLawful RepealReading.rambam ⟨5,5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨5,5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.passiveSuspension = true := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.Authority

/-- [Avodah Zarah 36a:4] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חבירו, אלא אם כן גדול הימנו בחכמה ובמנין -/
theorem az36a_greater_in_wisdom_and_number : actionLawful .rambam ⟨2, 2⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = true ∧ actionLawful .rambam ⟨2, 1⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 36a:10] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): חוץ משמונה עשר דבר, שאפילו יבא אליהו ובית דינו אין שומעין לו -/
theorem az36a_eighteen_decrees_no_repeal : actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = false ∧ actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .passiveSuspension = true := by decide +kernel

/-- [Avodah Zarah 36a:11] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הואיל ופשט איסורו ברוב ישראל -/
theorem az36a_not_spread_allows_repeal : actionLawful .strictEntrenchment ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, false, true, true, false⟩ .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, true, true, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 36a:11] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין גוזרין גזירה על הצבור אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem az36a_public_cannot_endure_allows_repeal : actionLawful .rambam ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true ∧ actionLawful .raavadTosafot ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true := by decide +kernel

end Daf_36a

namespace Daf_37b
open Talmud.Semantics.TempleAndPurity

/-- [Avodah Zarah 37b:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): דיקרב — טמא -/
theorem touch_corpse_becomes_av : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel ≠ TumahLevel.tahor := by decide +kernel

/-- [Avodah Zarah 37b:7] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וכל אשר יגע בו הטמא יטמא -/
theorem touch_av_still_impure : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel ≠ TumahLevel.tahor := by decide +kernel

/-- [Avodah Zarah 37b:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): דיקרב בדיקרב — טהור -/
theorem person_vessel_chain_ends_tahor : transmitTumah (transmitTumah (transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel) PurityTarget.personOrVessel) PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_37b

namespace Daf_39a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 39a:9] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חזא ביה קלפי ושרייה -/
theorem scaled_finned_fish_kosher : fishSpeciesKosher ⟨true, true⟩ = true := by decide +kernel

/-- [Avodah Zarah 39a:6] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כיון דלית ליה קלפי -/
theorem fish_without_scales_not_kosher : ∀ f : Bool, fishSpeciesKosher ⟨f, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 39a:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חפייה במשיכלי חיורי, חזא ביה קלפי ושרייה -/
theorem scaled_fish_item_pareve : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = .kosherPareve := by decide +kernel

end Daf_39a

namespace Daf_40a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 40a:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): ובדגים כל שיש לו סנפיר וקשקשת -/
theorem fish_species_needs_fins_and_scales : fishSpeciesKosher ⟨true, true⟩ = true ∧ fishSpeciesKosher ⟨true, false⟩ = false ∧ fishSpeciesKosher ⟨false, true⟩ = false := by decide +kernel

/-- [Avodah Zarah 40a:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ובדגים כל שיש לו סנפיר וקשקשת -/
theorem fish_item_status_by_signs : evaluateFoodKosher ⟨FoodKind.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = DietaryStatus.kosherPareve ∧ evaluateFoodKosher ⟨FoodKind.fish, ⟨false, false⟩, ⟨true, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Avodah Zarah 40a:12] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): סימני דגים -/
theorem fish_kosher_iff_fins_and_scales : ∀ s : FishSigns, fishSpeciesKosher s = true ↔ (s.hasFins = true ∧ s.hasScales = true) := by intro s; simp [fishSpeciesKosher]

end Daf_40a

namespace Daf_41b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 41b:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): התם אימר עבדום אימר לא עבדום -/
theorem az41b_broken_images_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Avodah Zarah 41b:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): עבודה זרה ודאי עבדוה -/
theorem az41b_certain_worship_no_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := false, doubt2HasPermittedBranch := true, independent := true } = false := by decide +kernel

/-- [Avodah Zarah 41b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem az41b_sfek_sfeika_needs_first_branch : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.doubt1HasPermittedBranch = true := by intro d; cases d with | mk a b c => cases a <;> cases b <;> cases c <;> decide +kernel

end Daf_41b

namespace Daf_64b
open Talmud.Semantics.EthicsAndNoahide

/-- [Avodah Zarah 64b:8] (machloket, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=1/3): כל שקיבל עליו שבע מצות שקבלו עליהם בני נח -/
theorem ger_toshav_sages_seven_noahide_laws : allNoahideLaws.length = 7 := by decide +kernel

/-- [Avodah Zarah 64b:7] (machloket, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=1/3): בפני שלשה חברים שלא לעבוד עבודה זרה -/
theorem ger_toshav_meir_idolatry_among_noahide_laws : allNoahideLaws.contains NoahideLaw.idolatry = true := by decide +kernel

end Daf_64b

namespace Daf_66a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 66a:2] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ומין במינו במשהו -/
theorem abaye_min_bemino_not_nullified : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 66a:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ומין בשאינו מינו בנותן טעם -/
theorem rava_different_species_nullified_at_sixty : mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 66a:1] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אביי אמר: במשהו, ורבא אמר: בנותן טעם -/
theorem abaye_rava_new_wine_in_grapes_dispute : mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true := by decide +kernel

end Daf_66a

namespace Daf_66b
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 66b:1] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=2/3): וכל מין במינו — במשהו -/
theorem min_bemino_bemashehu_rYehudah : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 66b:2] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=2/3): וכל מין בשאינו מינו בנותן טעם -/
theorem min_beshe_eino_mino_nullified : mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 66b:2] (machloket, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): רבא אמר: בנותן טעם -/
theorem same_species_dispute_chachamim_vs_rYehudah : mixturePermitted BitulShitta.chachamim ⟨1000, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_66b

namespace Daf_69a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 69a:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): והלכתא: אידי ואידי בשיתין, וכן כל איסורין שבתורה -/
theorem halakha_shishim_nullifies_all_torah_prohibitions : mixturePermitted BitulShitta.chachamim (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted BitulShitta.chachamim (⟨59, 1, false, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

/-- [Avodah Zarah 69a:3] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): רב אחאי שיער בחלא בחמשין -/
theorem fifty_parts_insufficient_sixty_sufficient : mixturePermitted BitulShitta.chachamim (⟨50, 1, false, false, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

/-- [Avodah Zarah 69a:2] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לא גרע מתרומה, דתנן: תרומה עולה באחד ומאה -/
theorem hundred_to_one_exceeds_sixty_threshold : mixturePermitted BitulShitta.chachamim (⟨100, 1, false, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted BitulShitta.chachamim (⟨100, 2, false, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

end Daf_69a

namespace Daf_70a
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 70a:10] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא גנבי ישראל נינהו -/
theorem az70a_rov_thieves_permit : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Avodah Zarah 70a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה ספק ספיקא -/
theorem az70a_sfek_sfeika_permits : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Avodah Zarah 70a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה ספק ספיקא -/
theorem az70a_sfek_sfeika_requires_independence : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.independent = true := by intro d; rcases d with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

end Daf_70a

namespace Daf_70b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 70b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא דאזלי בהדי פולמוסא ישראל נינהו -/
theorem az70b_rov_army_permits : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Avodah Zarah 70b:1] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אימר מגבה דחביתא שקלתיה -/
theorem az70b_rava_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true ∧ sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := false } = false := by decide +kernel

/-- [Avodah Zarah 70b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ישראל נינהו -/
theorem az70b_rov_overrides_karov_nonfixed : ∀ b : Bool, permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := b } = true := by decide +kernel

end Daf_70b

namespace Daf_73a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 73a:3] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): מין במינו — במשהו -/
theorem min_bemino_bemashehu_not_nullified : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 73a:3] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ושלא במינו — בנותן טעם -/
theorem shelo_bemino_threshold : mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Avodah Zarah 73a:2] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): יין ביין ומים במים בכל שהוא -/
theorem same_species_chachamim_vs_rYehudah : mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_73a

namespace Daf_73b
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 73b:10] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): מין במינו — במשהו, שלא במינו — בנותן טעם -/
theorem min_bemino_mashehu_shelo_bemino_notein_taam : mixturePermitted BitulShitta.rYehudah ⟨100, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨100, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Avodah Zarah 73b:11] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל איסורין שבתורה — במינן במשהו, שלא במינן — בנותן טעם -/
theorem rav_shmuel_different_species_sixty_threshold : mixturePermitted BitulShitta.rYehudah ⟨59, 1, false, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Avodah Zarah 73b:13] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): כל איסורין שבתורה, בין במינן בין שלא במינן — בנותן טעם -/
theorem yochanan_reish_lakish_vs_rav_shmuel_same_species : mixturePermitted BitulShitta.chachamim ⟨100, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨100, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.Kashrut

/-- [Avodah Zarah 74a:4] (kushya, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): ליתני נמי חמץ בפסח -/
theorem chametz_pesach_not_nullified_any_shitta : mixturePermitted BitulShitta.chachamim ⟨1000, 1, false, false, false, false, true⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨1000, 1, false, false, false, false, true⟩ = false := by decide +kernel

/-- [Avodah Zarah 74a:3] (mishnah, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): ובשר בחלב -/
theorem basar_bechalav_domesticated_torah_forbidden : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Avodah Zarah 74a:7] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): ככרות של בעל הבית לענין חמץ בפסח -/
theorem chametz_pesach_contrasts_ordinary_bitul : mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, true⟩ = false := by decide +kernel

end Daf_74a

end Talmud.Semantics.Corpus.AvodahZarah
