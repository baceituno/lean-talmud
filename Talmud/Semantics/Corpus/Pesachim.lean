import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity
import Talmud.Semantics.EthicsAndNoahide

/-! Layer 2 consensus-verified halakhic theorems for Tractate Pesachim.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 42 | Verified theorems: 120 -/

namespace Talmud.Semantics.Corpus.Pesachim

namespace Daf_9a
open Talmud.Semantics.MetaRules

/-- [Pesachim 9a:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אימור הוה, אימור לא הוה -/
theorem pesachim_9a_double_doubt_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true := by decide +kernel

/-- [Pesachim 9a:6] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוי ספק וודאי, ואין ספק מוציא מידי ודאי -/
theorem pesachim_9a_single_doubt_not_enough : sfekSfeikaPermits ⟨true, false, true⟩ = false ∧ sfekSfeikaPermits ⟨false, true, true⟩ = false := by decide +kernel

/-- [Pesachim 9a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem pesachim_9a_safek_vesafek_characterization : ∀ a b c : Bool, sfekSfeikaPermits ⟨a, b, c⟩ = true ↔ (a = true ∧ b = true ∧ c = true) := by decide +kernel

end Daf_9a

namespace Daf_9b
open Talmud.Semantics.MetaRules

/-- [Pesachim 9b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): והוי ספק וספק -/
theorem pesachim_9b_sfek_sfeika_requires_independence : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Pesachim 9b:11] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ספיקו אסור -/
theorem pesachim_9b_kavua_stringent_despite_majority : permittedByEvidence EvidenceRule.standardRov ⟨true, true, true⟩ = false := by decide +kernel

/-- [Pesachim 9b:12] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הלך אחר הרוב -/
theorem pesachim_9b_nimtza_follows_rov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_9b

namespace Daf_14a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 14a:8] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הכא בוולד וולד עסקינן, דהוי ליה שלישי -/
theorem pesachim_14a_sheni_touching_kodesh_gives_shlishi : transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood = TumahLevel.sheni := by decide +kernel

/-- [Pesachim 14a:15] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מכדי שמן שנפסל בטבול יום מאי הוי — שלישי -/
theorem pesachim_14a_oil_tevul_yom_shlishi : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 14a:10] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לא שנו אלא בחולין, אבל בתרומה וקדשים — עושה כיוצא בו -/
theorem pesachim_14a_abaye_chullin_vs_terumah_kodesh : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi := by decide +kernel

/-- [Pesachim 14a:11] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אבל בקדשים — עושה כיוצא בהן -/
theorem pesachim_14a_rabba_kodesh_differs_from_terumah : transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

end Daf_14a

namespace Daf_14b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 14b:1] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חרב הרי הוא כחלל. והויא ליה אב הטומאה -/
theorem pesachim_14b_sword_becomes_av : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon := by decide +kernel

/-- [Pesachim 14b:8] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): כל הפוסל את התרומה -/
theorem pesachim_14b_sheni_disqualifies_terumah : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 14b:12] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דמדאורייתא טהור מעליא -/
theorem pesachim_14b_vessel_from_rishon_tahor : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni := by decide +kernel

end Daf_14b

namespace Daf_15a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 15a:2] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מתניתין באב הטומאה דאורייתא וולד הטומאה דאורייתא -/
theorem pesachim_15a_av_and_rishon_terumah_biblical_impure : transmitTumah TumahLevel.aviAvot PurityTarget.terumahFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.av PurityTarget.terumahFood ≠ TumahLevel.tahor := by decide +kernel

/-- [Pesachim 15a:11] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אם על הבשר שנטמא בוולד הטומאה ששורפין אותו עם הבשר שנטמא באב הטומאה, זה טמא וזה טמא -/
theorem pesachim_15a_kodesh_av_and_rishon_both_impure : transmitTumah TumahLevel.av PurityTarget.kodeshFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.av PurityTarget.kodeshFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood ≠ TumahLevel.tahor := by decide +kernel

/-- [Pesachim 15a:12] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אף אנו מודים בתרומה שנטמאת בוולד הטומאה, ששורפין אותה עם התרומה שנטמאת באב הטומאה -/
theorem pesachim_15a_terumah_av_and_vlad_both_burned : transmitTumah TumahLevel.av PurityTarget.terumahFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood ≠ TumahLevel.tahor := by decide +kernel

end Daf_15a

namespace Daf_15b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 15b:16] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הכא בבשר שנטמא במשקין שנטמאו מחמת שרץ -/
theorem pesachim_15b_meat_via_sheretz_liquids : transmitTumah .av .chullinFood = .rishon ∧ transmitTumah (transmitTumah .av .chullinFood) .kodeshFood = .sheni := by decide +kernel

/-- [Pesachim 15b:8] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אב הטומאה דאורייתא וולד הטומאה דרבנן -/
theorem pesachim_15b_av_vs_derived_on_kodesh : transmitTumah .aviAvot .kodeshFood = .av ∧ transmitTumah .av .kodeshFood = .rishon ∧ transmitTumah .aviAvot .kodeshFood ≠ transmitTumah .av .kodeshFood := by decide +kernel

/-- [Pesachim 15b:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הפיגול והנותר והטמא -/
theorem pesachim_15b_pigul_distinct_from_pasul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = .invalidPasul := by decide +kernel

end Daf_15b

namespace Daf_16a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 16a:10] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מידי דהוה ארביעי בקדש -/
theorem pesachim_16a_revii_in_kodesh_from_shlishi : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 16a:10] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): רביעי בקדש לא איקרי טמא -/
theorem pesachim_16a_revii_terminal_in_kodesh : transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.revii PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 16a:2] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): לאוכלין טמאין, לכלים טהורין -/
theorem pesachim_16a_food_vs_vessel_from_rishon : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni := by decide +kernel

end Daf_16a

namespace Daf_16b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 16b:8] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אם עון פיגול — הרי כבר נאמר -/
theorem pesachim_16b_pigul_not_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Pesachim 16b:5] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): על הדם ועל הבשר ועל החלב שנטמא -/
theorem pesachim_16b_kodesh_tumah_levels : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

end Daf_16b

namespace Daf_17a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 17a:15] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הא שלישי — עביד רביעי -/
theorem shlishi_makes_revii_in_kodesh : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

/-- [Pesachim 17a:15] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רביעי הוא דלא עביד חמישי -/
theorem revii_makes_no_fifth_in_kodesh : transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 17a:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חמישי בקדש בעא מינייהו -/
theorem fifth_in_kodesh_is_tahor : transmitTumah (transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood) PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

end Daf_17a

namespace Daf_18a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 18a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לימד על ככר שני שעושה שלישי בחולין -/
theorem pesachim_18a_sheni_terumah_vs_chullin : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 18a:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): טומאה קלה מיהא ניטמאו -/
theorem pesachim_18a_light_impurity_still_transmits_to_food : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.aviAvot PurityTarget.chullinFood = TumahLevel.av := by decide +kernel

/-- [Pesachim 18a:12] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ומה כלי שמטמא משקה — אין מטמא כלי -/
theorem pesachim_18a_rishon_vessel_vs_food : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni := by decide +kernel

end Daf_18a

namespace Daf_18b
open Talmud.Semantics.MetaRules

/-- [Pesachim 18b:2] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין להיות כנדון -/
theorem chachamim_dayo_caps_at_half : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Pesachim 18b:2] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem rtarfon_drops_dayo_when_vacuous : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Pesachim 18b:2] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem dayo_shitot_differ_on_vacuous_case : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_18b

namespace Daf_19a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 19a:5] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): והרביעי בקודש פסול, והשלישי בתרומה -/
theorem pesachim_19a_revii_kodesh_shlishi_terumah : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Pesachim 19a:7] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): רביעי אין, חמישי לא. שלישי אין, רביעי לא. -/
theorem pesachim_19a_no_fifth_kodesh_no_fourth_terumah : transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 19a:1] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מי לא עסקינן דנגע בשני -/
theorem pesachim_19a_chullin_stops_at_sheni : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

end Daf_19a

namespace Daf_19b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 19b:3] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הא אין אוכל מטמא כלי -/
theorem pesachim_19b_food_does_not_defile_vessel : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 19b:3] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אין כלי מטמא כלי -/
theorem pesachim_19b_derived_levels_do_not_defile_vessel : ∀ s ∈ [TumahLevel.rishon, TumahLevel.sheni, TumahLevel.shlishi, TumahLevel.revii, TumahLevel.tahor], transmitTumah s PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 19b:11] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אדם וכלים נמי ליטמא -/
theorem pesachim_19b_corpse_defiles_person_and_vessel : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon := by decide +kernel

end Daf_19b

namespace Daf_20a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 20a:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שרץ שנמצא בתנור — הפת שבתוכו שניה, מפני שהתנור תחלה -/
theorem oven_sheretz_bread_sheni : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah (transmitTumah TumahLevel.av PurityTarget.personOrVessel) PurityTarget.chullinFood = TumahLevel.sheni := by decide +kernel

/-- [Pesachim 20a:12] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וניחזי להאי תנור כמאן דמלי טומאה דמי, ותיהוי האי פת ראשונה -/
theorem oven_as_full_of_tumah_would_make_bread_rishon : transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.chullinFood ≠ transmitTumah (transmitTumah TumahLevel.av PurityTarget.personOrVessel) PurityTarget.chullinFood := by decide +kernel

/-- [Pesachim 20a:10] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אלא רבי יהודה, והדר ביה -/
theorem liquids_rishon_do_not_defile_vessels : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 20b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הבשר שנטמא בולד הטומאה ששורפין אותו עם הבשר שנטמא באב הטומאה -/
theorem pesachim_20b_meat_av_and_walad_both_tamei : transmitTumah TumahLevel.av PurityTarget.kodeshFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.av PurityTarget.kodeshFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood ≠ TumahLevel.tahor := by decide +kernel

/-- [Pesachim 20b:4] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אף אנו מודים בתרומה שנטמאת בולד הטומאה ששורפין אותה עם התרומה שנטמאת באב הטומאה -/
theorem pesachim_20b_terumah_av_and_walad_both_burned : transmitTumah TumahLevel.av PurityTarget.terumahFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.av PurityTarget.terumahFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood ≠ TumahLevel.tahor := by decide +kernel

end Daf_20b

namespace Daf_22b
open Talmud.Semantics.EthicsAndNoahide

/-- [Pesachim 22b:2] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=3/3): אבר מן החי לבני נח -/
theorem ever_min_hachai_noahide_prohibition : NoahideLaw.limbFromLivingAnimal ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.limbFromLivingAnimal = false := by decide +kernel

/-- [Pesachim 22b:2] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): ולפני עור לא תתן מכשל -/
theorem lifnei_iver_nazir_wine_torah : evaluateLifneiIver true false = EnablingVerdict.prohibitedTorahLifneiIver := by decide +kernel

/-- [Pesachim 22b:2] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): הא לכלבים — שרי -/
theorem lifnei_iver_dogs_permitted : ∀ b : Bool, evaluateLifneiIver false b = EnablingVerdict.permitted := by decide +kernel

end Daf_22b

namespace Daf_25a
open Talmud.Semantics.Deontic

/-- [Pesachim 25a:2] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): שכן ענוש כרת -/
theorem chametz_karet_outranks_basar_bechalav_lav : Severity.rank Severity.torahKaret > Severity.rank Severity.torahSimple ∧ Severity.rank Severity.torahSimple > Severity.rank Severity.rabbinic := by decide +kernel

/-- [Pesachim 25a:9] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): זרוע ובא, הוסיף — אין, לא הוסיף — לא -/
theorem kilayim_added_only_if_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Pesachim 25a:7] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כלאי הכרם עיקרן נאסרין -/
theorem kilayim_initial_prohibition_from_permitted : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_25a

namespace Daf_29b
open Talmud.Semantics.Kashrut

/-- [Pesachim 29b:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): חמץ בזמנו, בין במינו בין שלא במינו — אסור -/
theorem chametz_in_time_forbidden_any_amount : mixturePermitted BitulShitta.chachamim ⟨1000, 1, true, false, false, false, true⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨1000, 1, false, false, false, false, true⟩ = false := by decide +kernel

/-- [Pesachim 29b:9] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ושלא בזמנו במינו — אסור, כרבי יהודה -/
theorem chametz_out_of_time_same_species_forbidden_rYehudah : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Pesachim 29b:12] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): בין במינן בין שלא במינן — מותרין, כרבי שמעון -/
theorem chametz_out_of_time_permitted_when_nullified : mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_29b

namespace Daf_31a
open Talmud.Semantics.Status

/-- [Pesachim 31a:2] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): אביי אמר, למפרע הוא גובה -/
theorem abaye_retroactive_no_violation : violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Pesachim 31a:2] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): ורבא אמר, מכאן ולהבא הוא גובה -/
theorem rava_prospective_violation_before_cancel : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Pesachim 31a:10] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): דמר סבר למפרע הוא גובה, ומר סבר מכאן ולהבא הוא גובה -/
theorem retroactive_vs_prospective_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_31a

namespace Daf_34b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 34b:12] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דנגעו להו בראשון, דהוו להו אינהו שני -/
theorem pesachim_34b_touch_rishon_yields_sheni : transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Pesachim 34b:12] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הכא דנגעו בשני, דהוו להו שלישי -/
theorem pesachim_34b_touch_sheni_yields_shlishi_for_terumah : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi := by decide +kernel

/-- [Pesachim 34b:1] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אפילו פיגול טעון עיבור צורה -/
theorem pesachim_34b_pigul_distinct_from_wrong_place_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_34b

namespace Daf_35a
open Talmud.Semantics.Moed

/-- [Pesachim 35a:4] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=3/3): בחטים, בשעורים, בכוסמין ובשיפון ובשיבולת שועל -/
theorem pesachim_35a_five_grains : isFiveGrain PesachGrain.wheat = true ∧ isFiveGrain PesachGrain.barley = true ∧ isFiveGrain PesachGrain.spelt = true ∧ isFiveGrain PesachGrain.rye = true ∧ isFiveGrain PesachGrain.oats = true := by decide +kernel

/-- [Pesachim 35a:6] (memra, kernel=Moed, app_votes=3/3, stmt_votes=2/3): הני אין, אורז ודוחן — לא -/
theorem pesachim_35a_rice_not_five_grain : isFiveGrain PesachGrain.riceOrLegumesKitniyot = false ∧ isFiveGrain PesachGrain.fruitOrVegetable = false := by decide +kernel

/-- [Pesachim 35a:7] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): דברים הבאים לידי חימוץ -/
theorem pesachim_35a_leavened_vs_matzah : permittedOnPesach PesachCustom.ashkenazic PesachGrain.wheat true = false ∧ permittedOnPesach PesachCustom.ashkenazic PesachGrain.wheat false = true := by decide +kernel

end Daf_35a

namespace Daf_35b
open Talmud.Semantics.Deontic

/-- [Pesachim 35b:20] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאמר: אין איסור חל על איסור -/
theorem rShimon_no_kolel_no_mosif_but_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Pesachim 35b:20] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הא מני, רבי שמעון היא -/
theorem rShimon_vs_chachamim_layering : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

/-- [Pesachim 35b:20] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואיסורא דחמץ להיכן אזלא? -/
theorem chametz_does_not_attach_to_tevel_rShimon : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahKaret LayerMechanism.plain = true := by decide +kernel

end Daf_35b

namespace Daf_40a
open Talmud.Semantics.Moed

/-- [Pesachim 40a:4] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ואם לתת, נתבקעו — אסורות, לא נתבקעו — מותרות -/
theorem barley_split_forbidden_unsplit_permitted : ∀ c : PesachCustom, (permittedOnPesach c PesachGrain.barley true = false ∧ permittedOnPesach c PesachGrain.barley false = true) := by intro c; cases c <;> decide

/-- [Pesachim 40a:9] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=1/3): שעורין הוא דלא, הא חיטי — שרי -/
theorem wheat_permitted_unless_leavened : permittedOnPesach PesachCustom.sephardic PesachGrain.wheat false = true ∧ permittedOnPesach PesachCustom.ashkenazic PesachGrain.wheat true = false := by decide +kernel

/-- [Pesachim 40a:2] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מי פירות נינהו, ומי פירות אינן מחמיצין -/
theorem fruit_never_chametz : ∀ c : PesachCustom, ∀ l : Bool, permittedOnPesach c PesachGrain.fruitOrVegetable l = true := by intro c l; cases c <;> cases l <;> decide

end Daf_40a

namespace Daf_42a
open Talmud.Semantics.Moed

/-- [Pesachim 42a:17] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): כל שהוא ממין דגן -/
theorem pesachim_42a_five_grain_leavened_forbidden : permittedOnPesach .sephardic .wheat true = false ∧ permittedOnPesach .ashkenazic .wheat true = false ∧ permittedOnPesach .sephardic .barley true = false ∧ permittedOnPesach .ashkenazic .rye true = false ∧ permittedOnPesach .sephardic .spelt true = false ∧ permittedOnPesach .ashkenazic .oats true = false := by decide +kernel

/-- [Pesachim 42a:12] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): אין לותתין השעורין בפסח -/
theorem pesachim_42a_barley_leavened_vs_not : permittedOnPesach .ashkenazic .barley false = true ∧ permittedOnPesach .sephardic .barley false = true ∧ permittedOnPesach .ashkenazic .barley true = false ∧ permittedOnPesach .sephardic .barley true = false := by decide +kernel

end Daf_42a

namespace Daf_43a
open Talmud.Semantics.Deontic

/-- [Pesachim 43a:13] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): על עירובו — בלאו, דברי רבי אליעזר -/
theorem eliezer_mixture_lav_below_karet : Severity.rank Severity.permitted < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Pesachim 43a:13] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): על עירובו — בלא כלום -/
theorem sages_mixture_nothing_below_lav : Severity.rank Severity.permitted = 0 ∧ Severity.rank Severity.permitted < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.permitted < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Pesachim 43a:18] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יכול יהא ענוש כרת? תלמוד לומר -/
theorem mixture_lav_not_karet_but_prohibited : Severity.torahSimple ≠ Severity.torahKaret ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_43a

namespace Daf_46a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 46a:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כגון דנגע שרץ בהאי בצק -/
theorem sheretz_touching_dough_makes_rishon : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon := by decide +kernel

/-- [Pesachim 46a:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אם רוצה בקיומו — הרי הוא כעריבה -/
theorem vessel_receives_from_av_not_from_rishon : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Pesachim 46a:5] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וכן לענין להוריד טומאה לעריבה -/
theorem dough_and_vessel_differ_under_rishon : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood ≠ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel := by decide +kernel

end Daf_46a

namespace Daf_47b
open Talmud.Semantics.Deontic

/-- [Pesachim 47b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לוקה חמש -/
theorem pesachim_47b_layered_lashes_kolel_mosif : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true ∧ prohibitionTakesEffect .rShimon .torahSimple .torahSimple .kolel = false ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .mosif = true := by decide +kernel

/-- [Pesachim 47b:7] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אפיק הבערה, ועייל גיד הנשה של נבילה -/
theorem pesachim_47b_neveilah_gid_simultaneous : prohibitionTakesEffect .rShimon .torahSimple .torahSimple .batAchat = true ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .batAchat = true ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .batAchat = true := by decide +kernel

/-- [Pesachim 47b:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): והיה ביום הששי והכינו -/
theorem pesachim_47b_mukzeh_on_permitted_object : prohibitionTakesEffect .rShimon .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .chachamim .permitted .torahSimple .plain = true := by decide +kernel

end Daf_47b

namespace Daf_53a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 53a:5] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פגי בית היני ואהיני דטובינא — חייבין במעשר -/
theorem pagei_beit_hini_obligated_maaser : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := true } = false := by decide +kernel

/-- [Pesachim 53a:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מקדיש בהמתו ואוכל קדשים בחוץ -/
theorem pesach_courtyard_valid_outside_invalid : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

/-- [Pesachim 53a:14] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאתה מאכיל את ישראל קדשים בחוץ -/
theorem kodashim_outside_temple_always_pasul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

end Daf_53a

namespace Daf_54b
open Talmud.Semantics.Moed

/-- [Pesachim 54b:6] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=2/3): אין בין תשעה באב ליום הכיפורים -/
theorem yk_biblical_tishabav_not : isBiblicalYomTovOrFast Festival.yomKippur = true ∧ isBiblicalYomTovOrFast Festival.tishaBav = false := by decide +kernel

/-- [Pesachim 54b:4] (mishnah, kernel=Moed, app_votes=2/3, stmt_votes=1/3): מקום שנהגו לעשות מלאכה בתשעה באב -/
theorem tishabav_work_vs_yom_kippur : yomTovActPermitted YomTovShitta.beitHillel Festival.tishaBav YomTovAct.buildingOrWriting = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.yomKippur YomTovAct.buildingOrWriting = false := by decide +kernel

/-- [Pesachim 54b:14] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אסור לו לאדם שיושיט אצבעו במים בתשעה באב -/
theorem washing_forbidden_without_pikuach_nefesh : yomKippurAfflictionPermitted YomKippurAffliction.washingForPleasure false = false := by decide +kernel

end Daf_54b

namespace Daf_64a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 64a:9] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): פסח בשאר ימות השנה שלמים הוי -/
theorem pesach_as_shelamim_valid_in_courtyard : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Pesachim 64a:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): נתמלאה העזרה -/
theorem pesach_courtyard_valid_outside_temple_invalid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_64a

namespace Daf_65b
open Talmud.Semantics.Deontic

/-- [Pesachim 65b:10] (mishnah, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אבל צלייתו והדחת קרביו — אינן דוחין את השבת -/
theorem pesachim_65b_roasting_not_override : asehOverridesLav {simultaneous := false, canFulfillBoth := true, lavSeverity := Severity.rabbinic} = false ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic} = true := by decide +kernel

/-- [Pesachim 65b:11] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אלו, שהן משום שבות — לא ידחו את השבת -/
theorem pesachim_65b_eliezer_kal_vachomer_shevut : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple} = true ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic} = true := by decide +kernel

/-- [Pesachim 65b:12] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הזאה תוכיח, שהיא משום מצוה, והיא משום שבות, ואינה דוחה את השבת -/
theorem pesachim_65b_akiva_hazaah_counterexample : asehOverridesLav {simultaneous := false, canFulfillBoth := true, lavSeverity := Severity.rabbinic} = false ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple} = true := by decide +kernel

end Daf_65b

namespace Daf_73a
open Talmud.Semantics.Shabbat

/-- [Pesachim 73a:4] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקלקל בחבורה -/
theorem mekalkel_exempt_from_chatat : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Pesachim 73a:5] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תיקן אם עלו לא ירדו -/
theorem constructive_act_is_torah_liable : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> rfl

/-- [Pesachim 73a:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תיקן להוציא מידי נבילה -/
theorem tikkun_separates_mekalkel_from_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false := by decide +kernel

end Daf_73a

namespace Daf_79a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 79a:15] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חרב הרי הוא כחלל -/
theorem pesachim_79a_corpse_knife_becomes_av : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.av ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon := by decide +kernel

/-- [Pesachim 79a:17] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): בשר הוא דמטמיא ליה, לגברא לא מטמיא ליה -/
theorem pesachim_79a_sheretz_knife_spoils_meat_not_person : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni := by decide +kernel

/-- [Pesachim 79a:16] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וקא מטמא לגברא -/
theorem pesachim_79a_corpse_vs_sheretz_knife_person : Talmud.Semantics.TempleAndPurity.transmitTumah (Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel) Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel ≠ Talmud.Semantics.TempleAndPurity.TumahLevel.tahor ∧ Talmud.Semantics.TempleAndPurity.transmitTumah (Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel) Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

end Daf_79a

namespace Daf_82a
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 82a:11] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הפסח שיצא או שנטמא -/
theorem pesach_outside_temple_invalid : evaluateKorban ({ korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Pesachim 82a:12] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): והבשר אשר יגע בכל טמא לא יאכל באש ישרף -/
theorem kodesh_touching_av_becomes_rishon : transmitTumah TumahLevel.av PurityTarget.kodeshFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.kodeshFood ≠ TumahLevel.tahor := by decide +kernel

/-- [Pesachim 82a:15] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אלא יוצא, אשכחן קדשי הקדשים -/
theorem both_korban_classes_outside_invalid : evaluateKorban ({ korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.invalidPasul ∧ evaluateKorban ({ korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_82a

namespace Daf_83b
open Talmud.Semantics.Deontic

/-- [Pesachim 83b:11] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ניתי עשה וידחי לא תעשה -/
theorem pesachim_83b_kushya_aseh_overrides_simple_lav : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true := by decide +kernel

/-- [Pesachim 83b:12] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ליתן לו בקר שני לשריפתו -/
theorem pesachim_83b_terutz_second_morning_no_override : asehOverridesLav ({ simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } : OverrideCase) = false := by decide +kernel

/-- [Pesachim 83b:14] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ולא מכשיריו -/
theorem pesachim_83b_rava_preparations_not_simultaneous : asehOverridesLav ({ simultaneous := false, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = false := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.Deontic

/-- [Pesachim 84a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה לא תעשה ועשה -/
theorem pesachim_84a_aseh_not_override_double : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Pesachim 84a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דיום טוב — עשה הוא -/
theorem pesachim_84a_simple_lav_overridden_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_84a

namespace Daf_85a
open Talmud.Semantics.Deontic

/-- [Pesachim 85a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואל תתמה, שהרי יבא עשה וידחה לא תעשה -/
theorem pesachim_85a_aseh_docheh_lav_marrow : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Pesachim 85a:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): נקלוף ביה פורתא ונתבריה -/
theorem pesachim_85a_no_override_when_both_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_85a

namespace Daf_87a
open Talmud.Semantics.Status

/-- [Pesachim 87a:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה יש ברירה -/
theorem pesachim_87a_yesh_bereirah_works_everywhere : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 87a:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בשעת שחיטה -/
theorem pesachim_87a_no_bereirah_needed_strict_reading : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah = false := by decide +kernel

/-- [Pesachim 87a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה יש ברירה -/
theorem pesachim_87a_bereirah_shittot_differ_on_torah : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.einBereirah Talmud.Semantics.Status.LawLevel.torah = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.einBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true := by decide +kernel

end Daf_87a

namespace Daf_89a
open Talmud.Semantics.Status

/-- [Pesachim 89a:16] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): שמע מינה יש ברירה -/
theorem pesachim_89a_yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 89a:17] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): כדי לזרזן במצות קאמר -/
theorem pesachim_89a_ein_bereirah_blocks_torah_only : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 89a:18] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אמרת דלא אמנינהו מעיקרא -/
theorem pesachim_89a_torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s h; cases s <;> first | rfl | (revert h; decide +kernel)

end Daf_89a

namespace Daf_98b
open Talmud.Semantics.TempleAndPurity

/-- [Pesachim 98b:2] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ישחטו בצפון -/
theorem asham_shelamim_north_both_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Pesachim 98b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אשם שנתערב בשלמים -/
theorem asham_needs_north_shelamim_anywhere : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Pesachim 98b:3] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אין מביאין קדשים לבית הפסול -/
theorem outside_temple_invalid_both_classes : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_98b

namespace Daf_101a
open Talmud.Semantics.Shabbat

/-- [Pesachim 101a:8] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): גורר אדם מטה כסא וספסל בשבת -/
theorem rShimon_permits_dragging_unintended : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Pesachim 101a:8] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ובלבד שלא יתכוין לעשות חריץ -/
theorem rShimon_intended_furrow_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Pesachim 101a:7] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): והלכה כרבי שמעון בגרירה -/
theorem dragging_shitta_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

end Daf_101a

namespace Daf_106a
open Talmud.Semantics.BerachotAndTefillah

/-- [Pesachim 106a:8] (memra, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): ביום מאי מברך? אמר רב יהודה -/
theorem pesachim_106a_kiddush_day_wine_hagefen : firstBlessingOf FoodBlessingCategory.grapeWine = FirstBeracha.hagefen ∧ firstBlessingOf FoodBlessingCategory.grapeWine ≠ FirstBeracha.shehakol ∧ afterBlessingOf FoodBlessingCategory.grapeWine true = AfterBeracha.alHagefen := by decide +kernel

/-- [Pesachim 106a:9] (memra, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=2/3): מכדי כל הברכות כולן -/
theorem pesachim_106a_hagefen_precedes_other_blessings : precedesInPriority FirstBeracha.hagefen FirstBeracha.mezonot = true ∧ precedesInPriority FirstBeracha.hagefen FirstBeracha.haetz = true ∧ precedesInPriority FirstBeracha.hagefen FirstBeracha.haadamah = true ∧ precedesInPriority FirstBeracha.hagefen FirstBeracha.shehakol = true := by decide +kernel

end Daf_106a

end Talmud.Semantics.Corpus.Pesachim
