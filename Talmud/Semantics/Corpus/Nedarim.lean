import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.Kashrut
import Talmud.Semantics.CivilLaw
import Talmud.Semantics.TempleAndPurity
import Talmud.Semantics.EthicsAndNoahide

/-! Layer 2 consensus-verified halakhic theorems for Tractate Nedarim.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 27 | Verified theorems: 76 -/

namespace Talmud.Semantics.Corpus.Nedarim

namespace Daf_3b
open Talmud.Semantics.Deontic

/-- [Nedarim 3b:2] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כמאן דאמר אין נזירות חל על נזירות -/
theorem nedarim_3b_no_nezirut_on_nezirut_plain : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nedarim 3b:2] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כמאן דאמר נזירות חל על נזירות -/
theorem nedarim_3b_nezirut_chal_al_nezirut_simultaneous : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_3b

namespace Daf_8a
open Talmud.Semantics.Deontic

/-- [Nedarim 8a:3] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): והלא מושבע ועומד הוא, ואין שבועה חלה על שבועה -/
theorem nedarim_8a_no_oath_on_oath : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nedarim 8a:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): כיון דאי בעי פטר נפשיה בקרית שמע שחרית וערבית -/
theorem nedarim_8a_dischargeable_oath_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_8a

namespace Daf_11a
open Talmud.Semantics.Status

/-- [Nedarim 11a:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): כל תנאי שאינו כתנאי בני גד ובני ראובן — אינו תנאי -/
theorem meir_requires_doubling_chanina_not : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Nedarim 11a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): לית ליה מכלל לאו אתה שומע הן -/
theorem meir_undoubled_condition_void_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

/-- [Nedarim 11a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): כל תנאי שאינו כתנאי בני גד ובני ראובן -/
theorem meir_all_bnei_gad_rules_needed : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ tenaiValid TenaiShitta.rMeir ⟨true, false, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rMeir ⟨true, true, false, true, true⟩ = false := by decide +kernel

end Daf_11a

namespace Daf_17a
open Talmud.Semantics.Deontic

/-- [Nedarim 17a:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יש נדר בתוך נדר, ואין שבועה בתוך שבועה -/
theorem nedarim_17a_mishnah_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nedarim 17a:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דמיגו דקא מיתוסף יומא יתירא -/
theorem nedarim_17a_ravhuna_added_day : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Nedarim 17a:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אין חלה נזירות על נזירות -/
theorem nedarim_17a_ravhuna_same_day_plain : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_17a

namespace Daf_17b
open Talmud.Semantics.Deontic

/-- [Nedarim 17b:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דלא חלה שבועה על שבועה -/
theorem identical_oath_repeated_not_effective : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nedarim 17b:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): שבועה שלא אוכל תאנים וענבים -/
theorem rav_huna_kolel_oath_does_not_take_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Nedarim 17b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מיגו דחל שבועה על ענבים -/
theorem rabba_kolel_oath_takes_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

/-- [Nedarim 17b:6] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רב הונא לא סבירא ליה כרבה -/
theorem huna_rabba_dispute_on_kolel_oath : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel ≠ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel := by decide +kernel

end Daf_17b

namespace Daf_18a
open Talmud.Semantics.Deontic

/-- [Nedarim 18a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אין שבועה חלה על שבועה -/
theorem no_plain_layering_oath_on_oath : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nedarim 18a:5] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כגון שקיבל עליו שתי נזירות בבת אחת -/
theorem simultaneous_nazirut_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Nedarim 18a:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אם נשאל על הראשונה — שניה חלה עליו -/
theorem rava_annulled_first_allows_second : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_18a

namespace Daf_21b
open Talmud.Semantics.Status

/-- [Nedarim 21b:7] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): אומרים לו לאדם: לב זה עליך? -/
theorem nedarim_21b_hatarah_uproots_retroactively : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.none 2 1 = true := by decide +kernel

/-- [Nedarim 21b:4] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): אין חכם רשאי להתיר אלא כעין ארבעה נדרים הללו -/
theorem nedarim_21b_hatarah_vs_hafarah_timing : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_21b

namespace Daf_22a
open Talmud.Semantics.Status

/-- [Nedarim 22a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אמר ליה: לא, ושרייה -/
theorem hatarah_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 22a:1] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): אמרה ליה: לא, ושרייה -/
theorem release_uproots_vow_vs_none : violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_22a

namespace Daf_23a
open Talmud.Semantics.Status

/-- [Nedarim 23a:3] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אמר: לא, ושריוה -/
theorem hatarah_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 23a:6] (terutz, kernel=Status, app_votes=3/3, stmt_votes=3/3): אמר: לא. ושרייה רב יוסף -/
theorem hatarah_vs_hafarah_contrast : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nedarim 23a:8] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): כל נדר שאני עתיד לידור הוא בטל -/
theorem none_differs_from_hatarah : ∀ c a : Nat, violatesVow CancelMode.none c a ≠ violatesVow CancelMode.hatarah c a := by intro c a; simp [violatesVow]

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.Status

/-- [Nedarim 23b:2] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): עקריה לתנאיה, וקיים ליה לנדריה -/
theorem nedarim_23b_condition_uprooted_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, false, true⟩ false = true := by decide +kernel

/-- [Nedarim 23b:3] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): עקריה לתנאיה וקיים לנדריה -/
theorem nedarim_23b_invalid_condition_act_stands_for_all : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, false, true⟩ c = true := by decide +kernel

/-- [Nedarim 23b:3] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): נדריה לית ביה ממשא -/
theorem nedarim_23b_vow_void_retroactive_vs_prospective : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

end Daf_23b

namespace Daf_27a
open Talmud.Semantics.Status

/-- [Nedarim 27a:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): נדר שהותר מקצתו — הותר כולו -/
theorem hatarah_uproots_all_times : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 27a:3] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): נדר מחמשה בני אדם כאחד, הותר לאחד מהם — הותרו כולן -/
theorem hatarah_retroactive_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nedarim 27a:9] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך מעכשיו אם לא באתי מכאן עד שנים עשר חדש -/
theorem valid_conditional_get_follows_condition : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

end Daf_27a

namespace Daf_31b
open Talmud.Semantics.CivilLaw

/-- [Nedarim 31b:2] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): נאנסו בהליכה — חייב -/
theorem nedarim_31b_going_liable_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Nedarim 31b:3] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): בחזרה — פטור, מפני שהוא כנושא שכר -/
theorem nedarim_31b_return_exempt_paid_guardian : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Nedarim 31b:4] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): נאנסו בהליכה חייב, בחזרה פטור -/
theorem nedarim_31b_going_return_differ : guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.ones false ≠ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.ones false := by decide +kernel

/-- [Nedarim 31b:5] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): חזרה דספסירא — הולכה היא -/
theorem nedarim_31b_broker_return_is_going : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false := by decide +kernel

end Daf_31b

namespace Daf_44b
open Talmud.Semantics.TempleAndPurity

/-- [Nedarim 44b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): ופטור מן המעשר -/
theorem hefker_vineyard_exempt_from_maaser : ∀ p : ProduceCase, p.ownedNotOwnerlessHefker = false → obligatedInTerumahMaaser p = false := by intro p; rcases p with ⟨a, b, c, d, e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- [Nedarim 44b:4] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אמאי פטור מן המעשר -/
theorem maaser_obligation_requires_ownership : ∀ p : ProduceCase, obligatedInTerumahMaaser p = true → p.ownedNotOwnerlessHefker = true := by intro p; rcases p with ⟨a, b, c, d, e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- [Nedarim 44b:2] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): עשר מיניה וביה -/
theorem owned_vs_hefker_maaser_distinction : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := false, finishedProcessing := true, isShemittahProduce := false } = false := by decide +kernel

end Daf_44b

namespace Daf_58a
open Talmud.Semantics.Kashrut

/-- [Nedarim 58a:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לא נתנו בהן חכמים שיעור -/
theorem nedarim_58a_matirin_no_bitul : mixturePermitted BitulShitta.chachamim ({ permittedParts := 60, forbiddenParts := 1, sameSpecies := true, isBeriah := false, davarSheyeshLoMatirin := false, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = true ∧ mixturePermitted BitulShitta.chachamim ({ permittedParts := 60, forbiddenParts := 1, sameSpecies := true, isBeriah := false, davarSheyeshLoMatirin := true, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = false := by decide +kernel

/-- [Nedarim 58a:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): וכל דבר שאין לו מתירין -/
theorem nedarim_58a_no_matirin_has_shiur : mixturePermitted BitulShitta.chachamim ({ permittedParts := 59, forbiddenParts := 1, sameSpecies := false, isBeriah := false, davarSheyeshLoMatirin := false, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim ({ permittedParts := 60, forbiddenParts := 1, sameSpecies := false, isBeriah := false, davarSheyeshLoMatirin := false, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = true := by decide +kernel

/-- [Nedarim 58a:2] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): השביעית אוסרת כל שהוא במינה -/
theorem nedarim_58a_shviit_min_bemino : mixturePermitted BitulShitta.rYehudah ({ permittedParts := 1000, forbiddenParts := 1, sameSpecies := true, isBeriah := false, davarSheyeshLoMatirin := false, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim ({ permittedParts := 1000, forbiddenParts := 1, sameSpecies := true, isBeriah := false, davarSheyeshLoMatirin := false, intentional := false, forbiddenIsChametzOnPesach := false } : MixtureCase) = true := by decide +kernel

end Daf_58a

namespace Daf_58b
open Talmud.Semantics.TempleAndPurity

/-- [Nedarim 58b:1] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): ומעשרן ודאי -/
theorem nedarim_58b_chasiyot_tithed_definitely : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true := by decide +kernel

/-- [Nedarim 58b:4] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): שניא שביעית -/
theorem nedarim_58b_shemittah_distinct_from_maaser : ∀ p : ProduceCase, p.isShemittahProduce = true → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

end Daf_58b

namespace Daf_62b
open Talmud.Semantics.EthicsAndNoahide

/-- [Nedarim 62b:4] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): לפני עור לא תתן מכשול -/
theorem nedarim_62b_lifnei_iver_torah_and_rabbinic : evaluateLifneiIver true false = EnablingVerdict.prohibitedTorahLifneiIver ∧ evaluateLifneiIver true true = EnablingVerdict.prohibitedRabbinicMesayea := by decide +kernel

/-- [Nedarim 62b:4] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): רוב עצים להסקה ניתנו -/
theorem nedarim_62b_wood_for_heating_permitted : ∀ b : Bool, evaluateLifneiIver false b = EnablingVerdict.permitted := by decide +kernel

/-- [Nedarim 62b:4] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): רוב עצים להסקה ניתנו -/
theorem nedarim_62b_permitted_iff_not_forbidden : ∀ a b : Bool, evaluateLifneiIver a b = EnablingVerdict.permitted ↔ a = false := by decide +kernel

end Daf_62b

namespace Daf_64b
open Talmud.Semantics.Status

/-- [Nedarim 64b:1] (memra, kernel=Status, app_votes=2/3, stmt_votes=2/3): אם כן אין נדרים נשאלין לחכם -/
theorem hatarah_uproots_vow_at_all_times : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 64b:3] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): כיון דכל נדרי לא סגיא להון דלאו חכם -/
theorem hatarah_retroactive_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

end Daf_64b

namespace Daf_65b
open Talmud.Semantics.Status

/-- [Nedarim 65b:5] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): והתירה רבי עקיבא -/
theorem akiva_hatarah_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 65b:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): אילו הייתי יודע שהוא כן, לא הייתי נודר -/
theorem petach_release_vs_no_release : violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_65b

namespace Daf_68a
open Talmud.Semantics.Status

/-- [Nedarim 68a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): בעל מיגז גייז, או מקליש קליש -/
theorem hafarah_differs_from_hatarah_before_cancel : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nedarim 68a:4] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אמרינן מיגז גייז -/
theorem migaz_gayiz_lakkia_before_cancel : ∀ c a : Nat, a < c → violatesVow CancelMode.hafarah c a = true := by intro c a h; simp [violatesVow, h]

/-- [Nedarim 68a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אמרינן מיגז גייז -/
theorem migaz_gayiz_no_violation_after_cancel : violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

end Daf_68a

namespace Daf_69a
open Talmud.Semantics.Status

/-- [Nedarim 69a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): לבית שמאי מיגז גייז -/
theorem hafarah_migaz_gayiz : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Nedarim 69a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): נשאלין על ההקם, ואין נשאלין על ההפר -/
theorem hatarah_retroactive_all_times : ∀ t : Nat, violatesVow CancelMode.hatarah 2 t = false := by intro t; rfl

/-- [Nedarim 69a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): נשאלין על ההקם, ואין נשאלין על ההפר -/
theorem hatarah_hafarah_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 ∧ violatesVow CancelMode.hatarah 2 3 = violatesVow CancelMode.hafarah 2 3 := by decide +kernel

end Daf_69a

namespace Daf_71b
open Talmud.Semantics.Status

/-- [Nedarim 71b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): ומיגז גייז -/
theorem bs_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Nedarim 71b:1] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולא מיגז גייז -/
theorem bh_not_migaz_gayiz_contrast : (∀ c a : Nat, violatesVow CancelMode.hatarah c a = false) ∧ violatesVow CancelMode.hafarah 2 1 = true := by exact ⟨fun c a => rfl, by decide +kernel⟩

/-- [Nedarim 71b:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אמר מר כשתיקה דמי -/
theorem silence_vow_stands : ∀ c a : Nat, violatesVow CancelMode.none c a = true := by intro c a; rfl

end Daf_71b

namespace Daf_75a
open Talmud.Semantics.Status

/-- [Nedarim 75a:7] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): לרבי אליעזר מיחל חלין ובטלין, או דלמא לא חלין כלל -/
theorem nedarim_75a_chalin_uvetalin_vs_lo_chalin : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nedarim 75a:6] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): את שבא לכלל הקם — בא לכלל הפר -/
theorem nedarim_75a_hafarah_prospective_only : ∀ t : Fin 3, violatesVow CancelMode.hatarah 2 t.val = false ∧ violatesVow CancelMode.hafarah 2 t.val = decide (t.val < 2) := by decide +kernel

/-- [Nedarim 75a:5] (mishnah, kernel=Status, app_votes=2/3, stmt_votes=1/3): לא אמר כלום -/
theorem nedarim_75a_no_cancel_still_violates : ∀ c a : Nat, violatesVow CancelMode.none c a = true := by intro c a; rfl

end Daf_75a

namespace Daf_77b
open Talmud.Semantics.Status

/-- [Nedarim 77b:3] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): מיעקר נדרא בעינן -/
theorem hatarah_uproots_retroactively : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 77b:6] (beraita, kernel=Status, app_votes=3/3, stmt_votes=2/3): והנדר בטל מאליו -/
theorem hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Nedarim 77b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): חכם שאמר בלשון בעל -/
theorem hakham_baal_modes_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_77b

namespace Daf_78a
open Talmud.Semantics.Status

/-- [Nedarim 78a:1] (beraita, kernel=Status, app_votes=3/3, stmt_votes=3/3): חכם מתיר, ואין בעל מתיר -/
theorem hatarah_retroactive_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 78a:1] (beraita, kernel=Status, app_votes=3/3, stmt_votes=2/3): בעל מפר ואין חכם מפר -/
theorem hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Nedarim 78a:6] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): חכם מתיר ואין בעל מתיר, בעל מפר ואין חכם מפר -/
theorem hatarah_hafarah_differ_before_cancel : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_78a

namespace Daf_79b
open Talmud.Semantics.Status

/-- [Nedarim 79b:6] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): לא תרחץ ולא ליתסרן פירות עולם אלו עלה -/
theorem nedarim_79b_no_bathing_no_prohibition : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Nedarim 79b:7] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): דלמא רחצה ואיתסרו פירות עולם עלה -/
theorem nedarim_79b_bathing_triggers_prohibition : ∀ c : Bool, conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ c = c := by decide +kernel

/-- [Nedarim 79b:3] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): אבל אין בהן ענוי נפש, כדאיתה תחותיה — הויא הפרה -/
theorem nedarim_79b_hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_79b

namespace Daf_83a
open Talmud.Semantics.Status

/-- [Nedarim 83a:1] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אינה סופגת את הארבעים -/
theorem hafarah_after_revocation_no_violation : violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Nedarim 83a:7] (beraita, kernel=Status, app_votes=3/3, stmt_votes=2/3): האשה שנדרה בנזיר ונטמאת, ואחר כך הפר לה בעלה -/
theorem hafarah_prior_tumah_still_violation : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nedarim 83a:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואחר כך הפר לה בעלה -/
theorem hafarah_violation_iff_before_revocation : ∀ a : Nat, violatesVow CancelMode.hafarah 2 a = true ↔ a < 2 := by intro a; simp [violatesVow]

end Daf_83a

namespace Daf_90b
open Talmud.Semantics.Status

/-- [Nedarim 90b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=3/3): והריני נזיר לכשאשאל עליו -/
theorem hatarah_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nedarim 90b:6] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): יפר לחלקו, ותהא משמשתו -/
theorem hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Nedarim 90b:2] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): נשאל על הראשון, ואחר כך נשאל על השני -/
theorem hatarah_violation_implies_hafarah_violation : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = true → violatesVow CancelMode.hafarah c a = true := by intro c a h; simp [violatesVow] at h

end Daf_90b

end Talmud.Semantics.Corpus.Nedarim
