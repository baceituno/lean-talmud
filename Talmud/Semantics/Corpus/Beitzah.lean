import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Beitzah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 30 | Verified theorems: 83 -/

namespace Talmud.Semantics.Corpus.Beitzah

namespace Daf_3b
open Talmud.Semantics.MetaRules

/-- [Beitzah 3b:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל ספיקא דאורייתא לחומרא -/
theorem beitzah_3b_safek_deoraita_lechumra_fixed : permittedByEvidence EvidenceRule.standardRov ⟨true, true, true⟩ = false ∧ permittedByEvidence EvidenceRule.karovPriority ⟨true, true, true⟩ = false := by decide +kernel

/-- [Beitzah 3b:7] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל ספיקא דרבנן לקולא -/
theorem beitzah_3b_safek_derabanan_sfek_sfeika : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Beitzah 3b:10] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ותבטל ברובא -/
theorem beitzah_3b_rov_vs_karov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_3b

namespace Daf_4b
open Talmud.Semantics.Authority

/-- [Beitzah 4b:12] (kushya, kernel=Authority, app_votes=2/3, stmt_votes=1/3): והשתא דידעינן בקביעא דירחא, מאי טעמא עבדינן תרי יומי -/
theorem beitzah_4b_lapsed_reason_repeal_readings : actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = true ∧ actionLawful .rambam ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = false ∧ actionLawful .strictEntrenchment ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Beitzah 4b:12] (terutz, kernel=Authority, app_votes=2/3, stmt_votes=1/3): הזהרו במנהג אבותיכם בידיכם -/
theorem beitzah_4b_reason_holds_no_repeal_but_suspension : actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, true, false⟩ .permanentRepeal = false ∧ actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, true, false⟩ .passiveSuspension = true := by decide +kernel

end Daf_4b

namespace Daf_5a
open Talmud.Semantics.Authority

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): צריך מנין אחר להתירו -/
theorem beitzah_5a_equal_court_cannot_repeal : actionLawful RepealReading.rambam (⟨5, 5⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הוי דבר שבמנין -/
theorem beitzah_5a_greater_court_can_repeal : actionLawful RepealReading.rambam (⟨6, 6⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): וכל דבר שבמנין -/
theorem beitzah_5a_wiser_but_not_larger_cannot_repeal : actionLawful RepealReading.rambam (⟨6, 5⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.Authority

/-- [Beitzah 5b:6] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): והא כרם רבעי דרבנן -/
theorem beitzah_rabbinic_repeal_needs_greater_court : actionLawful RepealReading.rambam ⟨3,3⟩ { source := NormSource.rabbinicGezeirah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨2,2⟩ { source := NormSource.rabbinicGezeirah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

/-- [Beitzah 5b:5] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): דבר שבמנין — צריך מנין אחר להתירו -/
theorem beitzah_torah_norm_no_permanent_repeal : actionLawful RepealReading.rambam ⟨9,9⟩ { source := NormSource.torah, enactingCourt := ⟨1,1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨9,9⟩ { source := NormSource.torah, enactingCourt := ⟨1,1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.passiveSuspension = true := by decide +kernel

/-- [Beitzah 5b:9] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אף מתקנת רבן יוחנן בן זכאי ואילך ביצה אסורה -/
theorem beitzah_lapsed_reason_readings_diverge : actionLawful RepealReading.raavadTosafot ⟨2,2⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨2,2⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

end Daf_5b

namespace Daf_7a
open Talmud.Semantics.Kashrut

/-- [Beitzah 7a:7] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): השוחט את התרנגולת ומצא בה ביצים גמורות -/
theorem egg_found_in_slaughtered_hen_is_kosher_pareve : evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherPareve := by decide +kernel

/-- [Beitzah 7a:7] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): מותרות לאכלן בחלב -/
theorem egg_with_milk_permitted_unlike_poultry_meat : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.pareve MeatMilkAction.eating = MeatMilkVerdict.permitted ∧ evaluateMeatMilk MeatMilkShitta.rYosiHaGelili MeatSource.pareve MeatMilkAction.eating = MeatMilkVerdict.permitted := by decide +kernel

end Daf_7a

namespace Daf_8b
open Talmud.Semantics.Deontic

/-- [Beitzah 8b:5] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): אתי עשה ודחי את לא תעשה כגון מילה בצרעת -/
theorem milah_betzaraat_aseh_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Beitzah 8b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): הכא, בעידנא דקא מעקר לאו — לא מוקים עשה -/
theorem no_simultaneity_no_override : asehOverridesLav { simultaneous := false, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Beitzah 8b:7] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יום טוב עשה ולא תעשה הוא — ואין עשה דוחה את לא תעשה ועשה -/
theorem yom_tov_double_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_8b

namespace Daf_9a
open Talmud.Semantics.Moed

/-- [Beitzah 9a:4] (mishnah, kernel=Moed, app_votes=2/3, stmt_votes=1/3): בית שמאי אומרים: אין מוליכין את הסולם משובך לשובך -/
theorem beitzah_9a_shammai_forbids_carrying : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.carryingNotForFood = false ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.carryingNotForFood = false := by decide +kernel

/-- [Beitzah 9a:4] (machloket, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אבל מטהו מחלון לחלון. ובית הלל מתירין. -/
theorem beitzah_9a_hillel_permits_shammai_forbids : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.carryingNotForFood = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.carryingNotForFood ≠ yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.carryingNotForFood := by decide +kernel

/-- [Beitzah 9a:5] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): הרואה אומר להטיח גגו הוא צריך -/
theorem beitzah_9a_building_forbidden_both : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.buildingOrWriting = false ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.buildingOrWriting = false := by decide +kernel

end Daf_9a

namespace Daf_9b
open Talmud.Semantics.Moed

/-- [Beitzah 9b:8] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): גבי שמחת יום טוב בית שמאי לחומרא ובית הלל לקולא -/
theorem beitzah_9b_carrying_shammai_strict_hillel_lenient : yomTovActPermitted .beitShammai .pesach .carryingNotForFood = false ∧ yomTovActPermitted .beitHillel .pesach .carryingNotForFood = true := by decide +kernel

/-- [Beitzah 9b:9] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): השוחט חיה ועוף ביום טוב -/
theorem beitzah_9b_slaughter_food_prep_permitted_both : yomTovActPermitted .beitShammai .pesach .foodPrepOchelNefesh = true ∧ yomTovActPermitted .beitHillel .pesach .foodPrepOchelNefesh = true ∧ yomTovActPermitted .beitShammai .sukkot .foodPrepOchelNefesh = true := by decide +kernel

/-- [Beitzah 9b:13] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אלמא, גבי שמחת יום טוב בית שמאי לחומרא ובית הלל לקולא -/
theorem beitzah_9b_hillel_at_least_as_lenient_sukkot : ∀ a ∈ [YomTovAct.foodPrepOchelNefesh, YomTovAct.carryingNotForFood, YomTovAct.transferExistingFire, YomTovAct.createNewFire, YomTovAct.buildingOrWriting], yomTovActPermitted .beitShammai .sukkot a = true → yomTovActPermitted .beitHillel .sukkot a = true := by decide +kernel

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.Status

/-- [Beitzah 10a:14] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכי תימא בית הלל לית להו ברירה -/
theorem beitzah_10a_hillel_has_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 10a:17] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכן אמר רבי אושעיא: לטהר את הפתחים מכאן ולהבא -/
theorem beitzah_10a_oshaya_ein_bereirah_torah : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 10a:17] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): מכאן ולהבא — אין, למפרע — לא -/
theorem beitzah_10a_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Beitzah 10a:18] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבא אמר: לעולם למפרע -/
theorem beitzah_10a_rava_retroactive_even_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

end Daf_10a

namespace Daf_10b
open Talmud.Semantics.MetaRules

/-- [Beitzah 10b:5] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_beats_karov_chanina : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Beitzah 10b:5] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Beitzah 10b:7] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הא איכא חד דמערב בהו -/
theorem mixed_branch_blocks_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := false, independent := true } = false := by decide +kernel

end Daf_10b

namespace Daf_11a
open Talmud.Semantics.MetaRules

/-- [Beitzah 11a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_beats_karov_nonfixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Beitzah 11a:2] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב וקרוב — הלך אחר הרוב -/
theorem karov_priority_differs_from_rov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Beitzah 11a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem standard_rov_follows_majority : ∀ m n : Bool, permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := m, nearestPermitted := n } = m := by decide +kernel

end Daf_11a

namespace Daf_12a
open Talmud.Semantics.Moed

/-- [Beitzah 12a:2] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=2/3): אין מוציאין לא את הקטן, ולא את הלולב, ולא את ספר תורה לרשות הרבים, ובית הלל מתירין -/
theorem beitzah_12a_carrying_shammai_prohibits_hillel_permits : yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.carryingNotForFood = false ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.sukkot YomTovAct.carryingNotForFood = true := by decide +kernel

/-- [Beitzah 12a:4] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): לא אמרינן מתוך שהותרה הוצאה לצורך — הותרה נמי שלא לצורך -/
theorem beitzah_12a_shammai_rejects_mitoch : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.carryingNotForFood = false := by decide +kernel

/-- [Beitzah 12a:4] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): דאי בית הלל, הא אמרי: מתוך שהותרה הוצאה לצורך — הותרה נמי שלא לצורך -/
theorem beitzah_12a_hillel_accepts_mitoch : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.carryingNotForFood = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.shavuot YomTovAct.carryingNotForFood = true := by decide +kernel

end Daf_12a

namespace Daf_12b
open Talmud.Semantics.Moed

/-- [Beitzah 12b:2] (memra, kernel=Moed, app_votes=3/3, stmt_votes=2/3): לא אמרינן מתוך שהותרה הוצאה לצורך הותרה נמי שלא לצורך -/
theorem beit_shammai_no_mitoch_carrying : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.carryingNotForFood = false := by decide +kernel

/-- [Beitzah 12b:3] (memra, kernel=Moed, app_votes=3/3, stmt_votes=2/3): כיון דאמרי מתוך שהותרה הוצאה לצורך הותרה נמי שלא לצורך -/
theorem beit_hillel_mitoch_carrying : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.carryingNotForFood = true := by decide +kernel

/-- [Beitzah 12b:4] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אין מוליכין חלה ומתנות לכהן ביום טוב -/
theorem carrying_gifts_machloket_yomtov : yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.carryingNotForFood = false ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.sukkot YomTovAct.carryingNotForFood = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.yomKippur YomTovAct.carryingNotForFood = false := by decide +kernel

end Daf_12b

namespace Daf_13a
open Talmud.Semantics.TempleAndPurity

/-- [Beitzah 13a:1] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אוכל מהן עראי, ופטור -/
theorem beitzah_13a_unfinished_ears_casual_eating_exempt : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := false, isShemittahProduce := false } = false := by decide +kernel

/-- [Beitzah 13a:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): רבי מחייב ורבי יוסי ברבי יהודה פוטר -/
theorem beitzah_13a_finished_vs_unfinished_liability : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := false, isShemittahProduce := false } = false := by decide +kernel

/-- [Beitzah 13a:6] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ומפריש על הזרע ואינו מפריש על העץ -/
theorem beitzah_13a_fenugreek_seed_obligated_stalk_exempt : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := false, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = false := by decide +kernel

end Daf_13a

namespace Daf_13b
open Talmud.Semantics.TempleAndPurity

/-- [Beitzah 13b:12] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): איזהו גרנן למעשר -/
theorem unfinished_processing_exempt_from_maaser : ∀ p : ProduceCase, p.finishedProcessing = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Beitzah 13b:12] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): משיעמיד ערמה -/
theorem finishing_processing_triggers_maaser_obligation : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := false, isShemittahProduce := false } = false := by decide +kernel

end Daf_13b

namespace Daf_21a
open Talmud.Semantics.Moed

/-- [Beitzah 21a:5] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): דאי אפשר לכזית בשר בלא שחיטה -/
theorem beitzah_21a_slaughter_for_food_permitted : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.shavuot YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.roshHashanah YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.sheminiAtzeret YomTovAct.foodPrepOchelNefesh = true := by decide +kernel

/-- [Beitzah 21a:6] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=1/3): ונאפת ביום טוב -/
theorem beitzah_21a_baking_for_food_both_shittot : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.foodPrepOchelNefesh ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.sukkot YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.shavuot YomTovAct.foodPrepOchelNefesh = true := by decide +kernel

end Daf_21a

namespace Daf_23b
open Talmud.Semantics.Shabbat

/-- [Beitzah 23b:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שאין מתכוין — אסור -/
theorem yehudah_davar_sheino_mitkaven_forbidden : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Beitzah 23b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שאין מתכוין — מותר -/
theorem shimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Beitzah 23b:9] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): תרי תנאי, ואליבא דרבי יהודה -/
theorem davar_sheino_mitkaven_shittot_differ : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

end Daf_23b

namespace Daf_28a
open Talmud.Semantics.Moed

/-- [Beitzah 28a:18] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=2/3): אין בין יום טוב לשבת אלא אוכל נפש בלבד -/
theorem yomtov_only_ochel_nefesh_permitted : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.buildingOrWriting = false := by decide +kernel

/-- [Beitzah 28a:18] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אוכל נפש בלבד -/
theorem yomkippur_no_ochel_nefesh_unlike_yomtov : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.yomKippur YomTovAct.foodPrepOchelNefesh = false := by decide +kernel

end Daf_28a

namespace Daf_28b
open Talmud.Semantics.Moed

/-- [Beitzah 28b:5] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אין בין יום טוב לשבת אלא אוכל נפש בלבד -/
theorem beitzah_28b_only_ochel_nefesh_differs : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.yomKippur YomTovAct.foodPrepOchelNefesh = false := by decide +kernel

/-- [Beitzah 28b:6] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ולא מכשיריו -/
theorem beitzah_28b_non_food_melacha_forbidden : yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.buildingOrWriting = false ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.shavuot YomTovAct.buildingOrWriting = false ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = true := by decide +kernel

end Daf_28b

namespace Daf_30a
open Talmud.Semantics.Shabbat

/-- [Beitzah 30a:12] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דמוקצה מחמת חסרון כיס, ואפילו רבי שמעון מודה -/
theorem chesron_kis_muktzeh_even_rshimon : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatChesronKis p = false := by intro s p; cases s <;> cases p <;> rfl

/-- [Beitzah 30a:13] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מני — רבי יהודה היא, דאית ליה מוקצה -/
theorem yehudah_has_muktzeh_nolad_for_use : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Beitzah 30a:11] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מני — רבי שמעון היא, דלית ליה מוקצה -/
theorem shimon_no_muktzeh_nolad_for_space : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forItsSpace = false := by decide +kernel

end Daf_30a

namespace Daf_33a
open Talmud.Semantics.Moed

/-- [Beitzah 33a:9] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): אין מוציאין את האור לא מן העצים -/
theorem beitzah_33a_no_new_fire : yomTovActPermitted .beitHillel .pesach .createNewFire = false ∧ yomTovActPermitted .beitShammai .pesach .createNewFire = false := by decide +kernel

/-- [Beitzah 33a:8] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ומגבב מן החצר ומדליק -/
theorem beitzah_33a_existing_fire_vs_new : yomTovActPermitted .beitShammai .sukkot .transferExistingFire = true ∧ yomTovActPermitted .beitShammai .sukkot .createNewFire = false ∧ yomTovActPermitted .beitHillel .shavuot .transferExistingFire = true := by decide +kernel

end Daf_33a

namespace Daf_33b
open Talmud.Semantics.Shabbat

/-- [Beitzah 33b:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אחד זה ואחד זה, אינו אלא משום שבות -/
theorem beitzah_33b_eliezer_vs_chachamim_secondary_purpose : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false := by decide +kernel

/-- [Beitzah 33b:4] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לחצוץ בו שיניו — לא יקטמנו, ואם קטמו — חייב חטאת -/
theorem beitzah_33b_smell_exempt_toothpick_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

/-- [Beitzah 33b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שובר אדם את החבית לאכול ממנה גרוגרות, ובלבד שלא יתכוין לעשות כלי -/
theorem beitzah_33b_breaking_barrel_unintended_vessel : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_33b

namespace Daf_34a
open Talmud.Semantics.Moed

/-- [Beitzah 34a:4] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אין מלבנין את הרעפים לצלות בהן -/
theorem beitzah_34a_no_tikkun_keli_on_biblical_yomtov : ∀ (s : YomTovShitta) (f : Festival), isBiblicalYomTovOrFast f = true → yomTovActPermitted s f YomTovAct.buildingOrWriting = false := by intro s f h; cases s <;> cases f <;> first | rfl | exact absurd h (by decide)

/-- [Beitzah 34a:8] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ואם בשביל לאפות — הרי זה מותר -/
theorem beitzah_34a_baking_permitted_building_not : ∀ (s : YomTovShitta), yomTovActPermitted s Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted s Festival.pesach YomTovAct.buildingOrWriting = false := by intro s; cases s <;> exact ⟨rfl, rfl⟩

end Daf_34a

namespace Daf_34b
open Talmud.Semantics.TempleAndPurity

/-- [Beitzah 34b:5] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): טעמא דשביעית — דלאו בר עשורי הוא -/
theorem shemittah_produce_not_obligated : ∀ p : ProduceCase, p.isShemittahProduce = true → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Beitzah 34b:4] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): אינה קובעת אלא בדבר שנגמרה מלאכתו -/
theorem unfinished_produce_not_obligated : ∀ p : ProduceCase, p.finishedProcessing = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Beitzah 34b:5] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הא בשאר שני שבוע — הכי נמי דאסור -/
theorem ordinary_year_finished_produce_obligated_shemittah_not : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := true } = false := by decide +kernel

end Daf_34b

namespace Daf_37a
open Talmud.Semantics.Moed

/-- [Beitzah 37a:16] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=3/3): בית שמאי אומרים: אין מוציאין לא את הקטן ולא את הלולב ולא את ספר תורה לרשות הרבים, ובית הלל מתירין -/
theorem beitzah_37a_carrying_shammai_forbids_hillel_permits : yomTovActPermitted YomTovShitta.beitShammai Festival.sukkot YomTovAct.carryingNotForFood = false ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.sukkot YomTovAct.carryingNotForFood = true := by decide +kernel

/-- [Beitzah 37a:15] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=2/3): לא קשיא: הא בית שמאי, הא בית הלל -/
theorem beitzah_37a_shammai_hillel_resolution_differ : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.carryingNotForFood ≠ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.carryingNotForFood := by decide +kernel

/-- [Beitzah 37a:11] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מעלה את הראשון על מנת לשוחטו ושוחטו -/
theorem beitzah_37a_slaughter_food_prep_permitted_both : yomTovActPermitted YomTovShitta.beitShammai Festival.pesach YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.foodPrepOchelNefesh = true := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.Status

/-- [Beitzah 37b:9] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי קא סבר יש ברירה — אפילו בהמה תשתרי -/
theorem rav_dilemma_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 37b:11] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): רבי הושעיא אמר: יש ברירה. ורבי יוחנן אמר: אין ברירה. -/
theorem hoshaya_yochanan_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Beitzah 37b:17] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): בדאורייתא, אבל בדרבנן — אית ליה -/
theorem ein_bereirah_rabbinic_only : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.Status

/-- [Beitzah 38a:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=3/3): בדאורייתא, אבל בדרבנן -/
theorem oshaya_bereirah_torah_vs_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 38a:2] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): לית ליה לרבי יוחנן ברירה -/
theorem never_bereirah_fails_rabbinic_unlike_oshaya : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 38a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הלכה כרבי אושעיא -/
theorem halakha_like_oshaya_differs_from_yesh : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true := by decide +kernel

end Daf_38a

namespace Daf_38b
open Talmud.Semantics.Kashrut

/-- [Beitzah 38b:2] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): דהוה ליה מין בשאינו מינו -/
theorem beitzah_38b_min_beshe_eino_mino_batel : mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Beitzah 38b:2] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): נהי דלרבי יהודה לא בטיל -/
theorem beitzah_38b_min_bemino_yehudah_vs_chachamim : mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true := by decide +kernel

/-- [Beitzah 38b:7] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לפי שאפשר לנבלה שתעשה שחוטה -/
theorem beitzah_38b_davar_sheyesh_lo_matirin_not_batel : mixturePermitted BitulShitta.chachamim ⟨600, 1, false, false, true, false, false⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨600, 1, false, false, true, false, false⟩ = false := by decide +kernel

end Daf_38b

namespace Daf_39a
open Talmud.Semantics.Shabbat

/-- [Beitzah 39a:4] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המוציא גחלת לרשות הרבים — חייב -/
theorem coal_carried_to_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Beitzah 39a:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): המוציא שלהבת כל שהוא — חייב -/
theorem flame_liability_iff_complete_akirah : ∀ b : Bool, (evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false b false false = ShabbatVerdict.torahLiable ↔ b = true) := by decide +kernel

/-- [Beitzah 39a:11] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כגון דאדייה אדויי לרשות הרבים -/
theorem flame_tossed_not_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

end Daf_39a

namespace Daf_39b
open Talmud.Semantics.Status

/-- [Beitzah 39b:5] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): וסבר רב נחמן יש ברירה -/
theorem yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 39b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין אומר: זה חלקו המגיעו משעה ראשונה לכך -/
theorem ein_bereirah_fails_in_torah_law : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 39b:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מר סבר: קנה, ומר סבר: לא קנה -/
theorem yesh_vs_ein_bereirah_differ_only_in_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic := by decide +kernel

end Daf_39b

end Talmud.Semantics.Corpus.Beitzah
