import Talmud.Semantics.Authority
import Talmud.Semantics.BerachotAndTefillah

/-! Layer 2 consensus-verified halakhic theorems for Tractate Berakhot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 31 | Verified theorems: 95 -/

namespace Talmud.Semantics.Corpus.Berakhot

namespace Daf_4b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 4b:5] (terutz, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): לאפוקי ממאן דאמר ״תפלת ערבית רשות״, קא משמע לן דחובה -/
theorem arvit_amidah_is_obligation_not_exempt : ∀ w s f o : Bool, dailyRitualObligation DailyRitual.amidah w s f o ≠ ObligationGrade.exempt := by intro w s f o; simp [dailyRitualObligation]

/-- [Berakhot 4b:2] (beraita, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): ואוכל פתו ומברך -/
theorem bread_requires_hamotzi_and_birkat_hamazon_only_with_shiur : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread false = AfterBeracha.none := by decide +kernel

end Daf_4b

namespace Daf_12a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 12a:10] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): דקא נקיט כסא דחמרא בידיה וקסבר דשכרא הוא -/
theorem wine_vs_shechar_distinct_blessings : firstBlessingOf FoodBlessingCategory.grapeWine = FirstBeracha.hagefen ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.grapeWine ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

/-- [Berakhot 12a:10] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): על כולם אם אמר -/
theorem shehakol_lowest_priority_catchall : [FirstBeracha.hamotzi, FirstBeracha.hagefen, FirstBeracha.mezonot, FirstBeracha.haetz, FirstBeracha.haadamah].all (fun b => precedesInPriority b FirstBeracha.shehakol) = true := by decide +kernel

/-- [Berakhot 12a:21] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כגון דאכל תמרי, וקסבר נהמא אכל -/
theorem dates_vs_bread_distinct_blessings : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit true = AfterBeracha.alHaetz ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

end Daf_12a

namespace Daf_15a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 15a:14] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): אלא גבי קריאת שמע דאורייתא -/
theorem shema_is_torah_for_man : dailyRitualObligation DailyRitual.shema false false false false = ObligationGrade.torah := by decide +kernel

/-- [Berakhot 15a:14] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): וברכה דרבנן ולא בברכה תליא מילתא -/
theorem blessing_is_rabbinic_when_not_satiated : dailyRitualObligation DailyRitual.birkatHamazon false false false false = ObligationGrade.rabbinic := by decide +kernel

/-- [Berakhot 15a:14] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): אלא גבי קריאת שמע דאורייתא, אבל תרומה — משום ברכה הוא -/
theorem shema_grade_differs_from_blessing_grade : dailyRitualObligation DailyRitual.shema false false false false ≠ dailyRitualObligation DailyRitual.birkatHamazon false false false false := by decide +kernel

end Daf_15a

namespace Daf_16a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 16a:14] (beraita, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): ואוכלין פתן ומברכין לפניה ולאחריה -/
theorem workers_bread_blessings : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread false = AfterBeracha.none := by decide +kernel

/-- [Berakhot 16a:14] (beraita, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): ומתפללין תפלה של שמונה עשרה -/
theorem workers_pray_private_amidah : liturgicalActPermitted LiturgicalAct.privateAmidah 0 = true ∧ dailyRitualObligation DailyRitual.amidah false false false false = ObligationGrade.rabbinic := by decide +kernel

/-- [Berakhot 16a:8] (mishnah, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): איני שומע לכם לבטל הימני מלכות שמים -/
theorem gamliel_shema_obligation : dailyRitualObligation DailyRitual.shema false false false false = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.shema true false false false = ObligationGrade.exempt := by decide +kernel

end Daf_16a

namespace Daf_17b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 17b:15] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): נשים ועבדים וקטנים פטורים מקריאת שמע ומן התפילין -/
theorem women_exempt_shema_tefillin : dailyRitualObligation DailyRitual.shema true false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tefillin true false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.shema false false false false = ObligationGrade.torah := by decide +kernel

/-- [Berakhot 17b:15] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): וחייבין בתפלה ובמזוזה ובברכת המזון -/
theorem women_obligated_tefillah_mezuzah_birkat : dailyRitualObligation DailyRitual.amidah true false false false ≠ ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.mezuzah true false false true ≠ ObligationGrade.exempt ∧ (∀ s : Bool, dailyRitualObligation DailyRitual.birkatHamazon true s false false ≠ ObligationGrade.exempt) := by decide +kernel

end Daf_17b

namespace Daf_20b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 20b:2] (kushya, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): מצות עשה שהזמן גרמא הוא -/
theorem shema_woman_exempt_man_torah : dailyRitualObligation DailyRitual.shema true true true true = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.shema false true true true = ObligationGrade.torah := by decide +kernel

/-- [Berakhot 20b:4] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ומן התפלין -/
theorem tefillin_woman_exempt : dailyRitualObligation DailyRitual.tefillin true true true true = ObligationGrade.exempt := by decide +kernel

/-- [Berakhot 20b:1] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): וחייבין בתפילה ובמזוזה ובברכת המזון -/
theorem women_obligated_amidah_mezuzah_birkat_hamazon : dailyRitualObligation DailyRitual.amidah true true true true ≠ ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.mezuzah true true true true ≠ ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.birkatHamazon true true true true ≠ ObligationGrade.exempt := by decide +kernel

/-- [Berakhot 20b:14] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כגון שאכל שיעורא דרבנן -/
theorem birkat_hamazon_rabbinic_when_not_satiated : dailyRitualObligation DailyRitual.birkatHamazon true false true true = ObligationGrade.rabbinic ∧ dailyRitualObligation DailyRitual.birkatHamazon true true true true = ObligationGrade.torah := by decide +kernel

end Daf_20b

namespace Daf_21a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 21a:2] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): קריאת שמע וברכת המזון דאורייתא, ותפלה דרבנן -/
theorem shema_birkat_torah_tefillah_rabbinic : dailyRitualObligation DailyRitual.shema false true true true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.birkatHamazon false true false false = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.amidah false false false false = ObligationGrade.rabbinic := by decide +kernel

/-- [Berakhot 21a:3] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): ואכלת ושבעת וברכת -/
theorem birkat_hamazon_torah_when_satiated : dailyRitualObligation DailyRitual.birkatHamazon false true false false = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.birkatHamazon false false false false = ObligationGrade.rabbinic ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

/-- [Berakhot 21a:9] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): ועל המזון מברך לאחריו -/
theorem mazon_after_blessing_requires_shiur : afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread false = AfterBeracha.none := by decide +kernel

end Daf_21a

namespace Daf_21b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 21b:4] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): כל דבר שבקדושה לא יהא פחות מעשרה -/
theorem kedushah_needs_ten : liturgicalActPermitted LiturgicalAct.kedushah 9 = false ∧ liturgicalActPermitted LiturgicalAct.kedushah 10 = true := by decide +kernel

/-- [Berakhot 21b:3] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ומר סבר אין יחיד אומר -/
theorem kedushah_minyan_not_private_amidah : requiresMinyan LiturgicalAct.kedushah = true ∧ requiresMinyan LiturgicalAct.privateAmidah = false := by decide +kernel

/-- [Berakhot 21b:7] (kushya, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): איבעיא להו: מהו להפסיק -/
theorem kaddish_needs_minyan : requiresMinyan LiturgicalAct.kaddish = true ∧ liturgicalActPermitted LiturgicalAct.kaddish 9 = false := by decide +kernel

end Daf_21b

namespace Daf_28b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 28b:1] (terutz, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): איבעי ליה למר לצלויי צלותא דמוספין ביחיד -/
theorem private_amidah_without_minyan : requiresMinyan LiturgicalAct.privateAmidah = false ∧ liturgicalActPermitted LiturgicalAct.privateAmidah 1 = true := by decide +kernel

/-- [Berakhot 28b:12] (mishnah, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): בכל יום ויום מתפלל אדם שמנה עשרה -/
theorem daily_amidah_always_obligatory : ∀ w s g o : Bool, dailyRitualObligation DailyRitual.amidah w s g o = ObligationGrade.rabbinic ∧ dailyRitualObligation DailyRitual.amidah w s g o ≠ ObligationGrade.exempt := by decide +kernel

end Daf_28b

namespace Daf_35a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 35a:1] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בורא פרי העץ -/
theorem tree_fruit_haetz : firstBlessingOf FoodBlessingCategory.otherTreeFruit = FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 35a:1] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בורא פרי הגפן -/
theorem wine_exception_hagefen : firstBlessingOf FoodBlessingCategory.grapeWine = FirstBeracha.hagefen ∧ firstBlessingOf FoodBlessingCategory.grapeWine ≠ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit := by decide +kernel

/-- [Berakhot 35a:1] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): המוציא לחם מן הארץ -/
theorem bread_exception_hamotzi : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsBread ≠ firstBlessingOf FoodBlessingCategory.groundProduce ∧ firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah := by decide +kernel

/-- [Berakhot 35a:2] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): טעונים ברכה לפניהם ולאחריהם -/
theorem wine_blessing_before_and_after : firstBlessingOf FoodBlessingCategory.grapeWine ≠ FirstBeracha.none ∧ afterBlessingOf FoodBlessingCategory.grapeWine true ≠ AfterBeracha.none ∧ afterBlessingOf FoodBlessingCategory.grapeWine false = AfterBeracha.none := by decide +kernel

end Daf_35a

namespace Daf_35b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 35b:13] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): שמן זית מברכין עליו -/
theorem olive_oil_haetz : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 35b:13] (kushya, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אשתני לעלויא אשתני לברכה -/
theorem wine_blessing_differs_from_tree_fruit : firstBlessingOf FoodBlessingCategory.grapeWine ≠ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit := by decide +kernel

/-- [Berakhot 35b:17] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אלא בחמשת המינין בלבד -/
theorem mezonot_only_five_grains : ∀ c : FoodBlessingCategory, firstBlessingOf c = FirstBeracha.mezonot → c = FoodBlessingCategory.fiveGrainsMezonot := by intro c h; cases c <;> first | rfl | (exact absurd h (by decide))

/-- [Berakhot 35b:20] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): לא קבעי אינשי סעודתייהו עלויה -/
theorem wine_after_blessing_not_three : afterBlessingOf FoodBlessingCategory.grapeWine true = AfterBeracha.alHagefen ∧ afterBlessingOf FoodBlessingCategory.grapeWine true ≠ AfterBeracha.birkatHamazon := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 36a:5] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): קמחא דחיטי, רב יהודה אמר: ״בורא פרי האדמה״ -/
theorem flour_dispute_haadamah_vs_shehakol : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

/-- [Berakhot 36a:6] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): שמן זית מברכין עליו ״בורא פרי העץ״ -/
theorem olive_oil_haetz : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit ≠ firstBlessingOf FoodBlessingCategory.groundProduce := by decide +kernel

/-- [Berakhot 36a:12] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): על המלח ועל הזמית אומר ״שהכל נהיה בדברו״ -/
theorem salt_zemit_shehakol : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ precedesInPriority FirstBeracha.haadamah FirstBeracha.shehakol = true := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 36b:13] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): לאו פירא נינהו -/
theorem berakhot_36b_kafrisin_haadamah_not_haetz : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 36b:14] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): פלפלי, רב ששת אמר -/
theorem berakhot_36b_pilpelei_shehakol : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther ≠ FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 36b:18] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): סבר סמידא עיקר -/
theorem berakhot_36b_dayesa_mezonot_vs_shehakol : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

end Daf_36b

namespace Daf_37a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 37a:7] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): הכוסס את האורז מברך עליו -/
theorem raw_rice_chewed_haadamah : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ afterBlessingOf FoodBlessingCategory.groundProduce true = AfterBeracha.boreiNefashot := by decide +kernel

/-- [Berakhot 37a:6] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): בתחלה מברך עליה ״בורא מיני מזונות״ -/
theorem ground_grain_no_slices_mezonot : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsMezonot true = AfterBeracha.alHamichyah := by decide +kernel

/-- [Berakhot 37a:6] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): בתחלה מברך עליה ״המוציא לחם מן הארץ״ -/
theorem grain_slices_intact_hamotzi_birkat_hamazon : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

/-- [Berakhot 37a:3] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): בתחלה מברך עליו ״שהכל נהיה בדברו״ -/
theorem rice_bread_shehakol_borei_nefashot : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ afterBlessingOf FoodBlessingCategory.meatFishDairyOther true = AfterBeracha.boreiNefashot := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 37b:4] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כל שיש בו מחמשת המינים מברכין עליו -/
theorem rav_shmuel_five_grains_mezonot : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot := by decide +kernel

/-- [Berakhot 37b:4] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): דובשא עיקר -/
theorem rava_honey_primary_vs_flour_primary : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

/-- [Berakhot 37b:5] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): ולבסוף מברך עליו שלש ברכות -/
theorem rav_yosef_chavitza_kezayit_bread : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

/-- [Berakhot 37b:5] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): ולבסוף ברכה אחת מעין שלש -/
theorem rav_yosef_chavitza_no_kezayit_mezonot : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsMezonot true = AfterBeracha.alHamichyah := by decide +kernel

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 38a:1] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): גובלא בעלמא הוא -/
theorem kuba_mezonot_not_hamotzi : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot ≠ FirstBeracha.hamotzi := by decide +kernel

/-- [Berakhot 38a:2] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): מר זוטרא קבע סעודתיה עלויה -/
theorem mar_zutra_bread_hamotzi_and_birkat_hamazon : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

/-- [Berakhot 38a:4] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): זיעה בעלמא הוא -/
theorem date_honey_shehakol_lower_priority : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ precedesInPriority FirstBeracha.haetz FirstBeracha.shehakol = true := by decide +kernel

/-- [Berakhot 38a:7] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): במלתייהו קיימי כדמעיקרא -/
theorem trima_dates_haetz_and_al_haetz : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit true = AfterBeracha.alHaetz := by decide +kernel

end Daf_38a

namespace Daf_38b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 38b:4] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): שלקות מברכין עליהם ״בורא פרי האדמה״ -/
theorem rav_cooked_vegetables_haadamah : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah := by decide +kernel

/-- [Berakhot 38b:4] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): שלקות מברכין עליהן ״שהכל נהיה בדברו״ -/
theorem ulla_shehakol_differs_from_haadamah : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

/-- [Berakhot 38b:11] (kushya, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): ולבסוף מברך עליו ברכה אחת מעין שלש -/
theorem olive_haetz_then_me_ein_shalosh : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit true = AfterBeracha.alHaetz := by decide +kernel

/-- [Berakhot 38b:12] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בורא נפשות רבות וחסרונן על כל מה שברא -/
theorem shehakol_category_after_borei_nefashot : afterBlessingOf FoodBlessingCategory.meatFishDairyOther true = AfterBeracha.boreiNefashot := by decide +kernel

end Daf_38b

namespace Daf_39a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 39a:6] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): הלכך פירא עדיף -/
theorem berakhot_39a_peira_adif_haadamah_precedes_shehakol : precedesInPriority (firstBlessingOf FoodBlessingCategory.groundProduce) (firstBlessingOf FoodBlessingCategory.meatFishDairyOther) = true := by decide +kernel

/-- [Berakhot 39a:7] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): דכולי עלמא שלקות ופרגיות -/
theorem berakhot_39a_both_shehakol_no_blessing_priority : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ precedesInPriority FirstBeracha.shehakol FirstBeracha.shehakol = false := by decide +kernel

/-- [Berakhot 39a:9] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): תבשילא דסלקא, דלא מפשו בה קמחא -/
theorem berakhot_39a_cooked_vegetable_haadamah_not_mezonot : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.mezonot := by decide +kernel

end Daf_39a

namespace Daf_40a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 40a:12] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ועל פירות הארץ -/
theorem ground_produce_not_haetz : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 40a:12] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): שהכל נהיה בדברו -/
theorem shehakol_lowest_priority : ∀ c : FoodBlessingCategory, firstBlessingOf c ≠ FirstBeracha.none → berachaPriority (firstBlessingOf c) ≤ berachaPriority FirstBeracha.shehakol := by intro c; cases c <;> decide

/-- [Berakhot 40a:15] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): קא משמע לן, היכא מברכינן בורא פרי העץ -/
theorem wheat_bread_hamotzi_not_haetz : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsBread ≠ FirstBeracha.haetz ∧ precedesInPriority FirstBeracha.hamotzi FirstBeracha.haetz = true := by decide +kernel

end Daf_40a

namespace Daf_40b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 40b:14] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בשר בהמות חיות ועופות ודגים -/
theorem meat_fish_dairy_shehakol_borei_nefashot : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ afterBlessingOf FoodBlessingCategory.meatFishDairyOther true = AfterBeracha.boreiNefashot ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsBread ≠ FirstBeracha.shehakol := by decide +kernel

/-- [Berakhot 40b:1] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): לא מברכינן עליה ״בורא פרי העץ״ אלא ״בורא פרי האדמה״ -/
theorem ground_produce_haadamah_not_haetz : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.otherTreeFruit = FirstBeracha.haetz := by decide +kernel

/-- [Berakhot 40b:13] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אם יש ביניהן מין שבעה — עליו הוא מברך -/
theorem seven_species_precedes_shehakol_item : precedesInPriority (firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit) (firstBlessingOf FoodBlessingCategory.meatFishDairyOther) = true ∧ precedesInPriority (firstBlessingOf FoodBlessingCategory.meatFishDairyOther) (firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit) = false := by decide +kernel

end Daf_40b

namespace Daf_41a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 41a:2] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): מחלוקת בשברכותיהן שוות -/
theorem seven_species_and_other_tree_fruit_equal_blessings : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = firstBlessingOf FoodBlessingCategory.otherTreeFruit := by decide +kernel

/-- [Berakhot 41a:2] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): דברי הכל מברך על זה, וחוזר ומברך על זה -/
theorem radish_and_olive_have_different_blessings : firstBlessingOf FoodBlessingCategory.groundProduce ≠ firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit := by decide +kernel

/-- [Berakhot 41a:7] (terutz, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אמר רבי ירמיה: להקדים -/
theorem olive_precedes_radish_in_priority : precedesInPriority (firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit) (firstBlessingOf FoodBlessingCategory.groundProduce) = true := by decide +kernel

end Daf_41a

namespace Daf_41b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 41b:6] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): טעונין ברכה בין לפניהם בין לאחריהם -/
theorem sheshet_figs_grapes_before_and_after : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit true = AfterBeracha.alHaetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit false = AfterBeracha.none := by decide +kernel

/-- [Berakhot 41b:5] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): זה שני ל״ארץ״, וזה חמישי ל״ארץ״ -/
theorem dates_pomegranates_same_blessing_no_kernel_priority : precedesInPriority (firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit) (firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit) = false := by decide +kernel

/-- [Berakhot 41b:6] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): פת פוטרת כל מיני מאכל, ויין פוטר כל מיני משקים -/
theorem chiya_bread_and_wine_priority : precedesInPriority (firstBlessingOf FoodBlessingCategory.fiveGrainsBread) (firstBlessingOf FoodBlessingCategory.groundProduce) = true ∧ precedesInPriority (firstBlessingOf FoodBlessingCategory.grapeWine) (firstBlessingOf FoodBlessingCategory.waterForThirst) = true := by decide +kernel

end Daf_41b

namespace Daf_42a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 42a:3] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): פת הבאה בכסנין מברכין עליה -/
theorem pat_haba_bekisnin_hamotzi_vs_mezonot : firstBlessingOf FoodBlessingCategory.fiveGrainsBread = FirstBeracha.hamotzi ∧ firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot ≠ FirstBeracha.hamotzi := by decide +kernel

/-- [Berakhot 42a:2] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): אלא כל שאחרים קובעים עליו סעודה, צריך לברך -/
theorem kevia_seudah_requires_birkat_hamazon : afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread false = AfterBeracha.none := by decide +kernel

/-- [Berakhot 42a:9] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): על הפרפרת — לא פטר את הפת -/
theorem bread_precedes_parperet_not_conversely : precedesInPriority (firstBlessingOf FoodBlessingCategory.fiveGrainsBread) (firstBlessingOf FoodBlessingCategory.meatFishDairyOther) = true ∧ precedesInPriority (firstBlessingOf FoodBlessingCategory.meatFishDairyOther) (firstBlessingOf FoodBlessingCategory.fiveGrainsBread) = false := by decide +kernel

end Daf_42a

namespace Daf_42b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 42b:8] (mishnah, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): ברך על הפת, פטר את הפרפרת -/
theorem bread_priority_over_relish : precedesInPriority .hamotzi (firstBlessingOf .groundProduce) = true := by decide +kernel

/-- [Berakhot 42b:8] (mishnah, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): על הפרפרת, לא פטר את הפת -/
theorem relish_blessing_not_bread_blessing : firstBlessingOf .groundProduce ≠ firstBlessingOf .fiveGrainsBread ∧ precedesInPriority (firstBlessingOf .groundProduce) .hamotzi = false := by decide +kernel

/-- [Berakhot 42b:1] (mishnah, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): בא להם יין בתוך המזון -/
theorem wine_blessings_shiur : firstBlessingOf .grapeWine = .hagefen ∧ afterBlessingOf .grapeWine true = .alHagefen ∧ afterBlessingOf .grapeWine false = .none := by decide +kernel

end Daf_42b

namespace Daf_44a
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 44a:8] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): השותה מים לצמאו -/
theorem water_for_thirst_shehakol : firstBlessingOf FoodBlessingCategory.waterForThirst = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.waterNotForThirst = FirstBeracha.none := by decide +kernel

/-- [Berakhot 44a:12] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): כל שהוא משבעת המינין -/
theorem seven_species_haetz_then_al_haetz : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit true = AfterBeracha.alHaetz ∧ afterBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit false = AfterBeracha.none := by decide +kernel

/-- [Berakhot 44a:11] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כל שהוא מחמשת המינין -/
theorem five_grains_mezonot_then_al_hamichyah : firstBlessingOf FoodBlessingCategory.fiveGrainsMezonot = FirstBeracha.mezonot ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsMezonot true = AfterBeracha.alHamichyah ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true ≠ AfterBeracha.alHamichyah := by decide +kernel

end Daf_44a

namespace Daf_44b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 44b:1] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): על הביעא ועל מיני קופרא -/
theorem eggs_shehakol_then_borei_nefashot : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ afterBlessingOf FoodBlessingCategory.meatFishDairyOther true = AfterBeracha.boreiNefashot := by decide +kernel

/-- [Berakhot 44b:1] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ורב פפא אמר: אפילו מיא -/
theorem rav_papa_water_like_vegetables_and_eggs_after : afterBlessingOf FoodBlessingCategory.waterForThirst true = AfterBeracha.boreiNefashot ∧ afterBlessingOf FoodBlessingCategory.groundProduce true = afterBlessingOf FoodBlessingCategory.waterForThirst true ∧ afterBlessingOf FoodBlessingCategory.meatFishDairyOther true = afterBlessingOf FoodBlessingCategory.waterForThirst true := by decide +kernel

/-- [Berakhot 44b:4] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כל שטעון ברכה לאחריו -/
theorem after_blessing_implies_before_instances : (afterBlessingOf FoodBlessingCategory.waterForThirst true ≠ AfterBeracha.none ∧ firstBlessingOf FoodBlessingCategory.waterForThirst ≠ FirstBeracha.none) ∧ (afterBlessingOf FoodBlessingCategory.groundProduce true ≠ AfterBeracha.none ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.none) ∧ (afterBlessingOf FoodBlessingCategory.meatFishDairyOther true ≠ AfterBeracha.none ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther ≠ FirstBeracha.none) := by decide +kernel

/-- [Berakhot 44b:4] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ויש שטעון ברכה לפניו -/
theorem before_without_after_below_shiur : firstBlessingOf FoodBlessingCategory.groundProduce ≠ FirstBeracha.none ∧ afterBlessingOf FoodBlessingCategory.groundProduce false = AfterBeracha.none := by decide +kernel

end Daf_44b

namespace Daf_47b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 47b:16] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): תשעה ועבד — מצטרפין -/
theorem nine_plus_slave_completes_minyan : liturgicalActPermitted LiturgicalAct.kaddish 9 = false ∧ liturgicalActPermitted LiturgicalAct.kaddish (9 + 1) = true := by decide +kernel

/-- [Berakhot 47b:15] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אבל עושין אותו סניף לעשרה -/
theorem child_as_tenth_enables_minyan_acts : liturgicalActPermitted LiturgicalAct.kedushah (9 + 1) = true ∧ liturgicalActPermitted LiturgicalAct.priestlyBlessing 9 = false ∧ liturgicalActPermitted LiturgicalAct.privateAmidah 9 = true := by decide +kernel

/-- [Berakhot 47b:6] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): רבי נתן אומר: כל שאין מזוזה על פתחו -/
theorem mezuzah_obligation_of_dwelling_owner : dailyRitualObligation DailyRitual.mezuzah false false false true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.mezuzah false false false false = ObligationGrade.exempt := by decide +kernel

end Daf_47b

namespace Daf_48b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 48b:5] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): מנין לברכת המזון מן התורה -/
theorem birkat_hamazon_torah_when_satiated : dailyRitualObligation DailyRitual.birkatHamazon false true false false = ObligationGrade.torah := by decide +kernel

/-- [Berakhot 48b:5] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ואכלת ושבעת וברכת -/
theorem birkat_hamazon_satiation_distinction : dailyRitualObligation DailyRitual.birkatHamazon false true false false ≠ dailyRitualObligation DailyRitual.birkatHamazon false false false false := by decide +kernel

/-- [Berakhot 48b:1] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): אינו מוציא עד שיאכל כזית דגן -/
theorem bread_after_blessing_requires_shiur : afterBlessingOf FoodBlessingCategory.fiveGrainsBread false = AfterBeracha.none ∧ afterBlessingOf FoodBlessingCategory.fiveGrainsBread true = AfterBeracha.birkatHamazon := by decide +kernel

end Daf_48b

namespace Daf_49b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 49b:9] (machloket, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): אכילה שיש בה שביעה -/
theorem birkat_hamazon_torah_iff_satiated : dailyRitualObligation DailyRitual.birkatHamazon false true false false = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.birkatHamazon false false false false = ObligationGrade.rabbinic := by decide +kernel

/-- [Berakhot 49b:4] (terutz, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): תפלה דחובה היא -/
theorem amidah_always_obligatory : ∀ w s f d : Bool, dailyRitualObligation DailyRitual.amidah w s f d = ObligationGrade.rabbinic ∧ dailyRitualObligation DailyRitual.amidah w s f d ≠ ObligationGrade.exempt := by intro w s f d; constructor <;> simp [dailyRitualObligation]

end Daf_49b

namespace Daf_50b
open Talmud.Semantics.BerachotAndTefillah

/-- [Berakhot 50b:5] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בין כך ובין כך, מברכין עליו -/
theorem sages_wine_hagefen_either_way : firstBlessingOf FoodBlessingCategory.grapeWine = FirstBeracha.hagefen ∧ afterBlessingOf FoodBlessingCategory.grapeWine true = AfterBeracha.alHagefen := by decide +kernel

/-- [Berakhot 50b:5] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): אין מברכין עליו -/
theorem eliezer_undiluted_wine_haetz_differs_from_hagefen : firstBlessingOf FoodBlessingCategory.sevenSpeciesTreeFruit = FirstBeracha.haetz ∧ firstBlessingOf FoodBlessingCategory.grapeWine ≠ FirstBeracha.haetz ∧ precedesInPriority FirstBeracha.hagefen FirstBeracha.haetz = true := by decide +kernel

end Daf_50b

namespace Daf_63a
open Talmud.Semantics.Authority

/-- [Berakhot 63a:25] (machloket, kernel=Authority, app_votes=2/3, stmt_votes=1/3): כבר בנית ואי אתה יכול לסתור, כבר גדרת ואי אתה יכול לפרוץ -/
theorem entrenched_gezeirah_no_permanent_repeal_strict : actionLawful RepealReading.strictEntrenchment (CourtRank.mk 9 9) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Berakhot 63a:25] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): כבר בנית ואי אתה יכול לסתור, כבר גדרת ואי אתה יכול לפרוץ -/
theorem equal_court_cannot_repeal_but_bypass_remains : actionLawful RepealReading.rambam (CourtRank.mk 5 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.rambam (CourtRank.mk 5 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) = true := by decide +kernel

end Daf_63a

end Talmud.Semantics.Corpus.Berakhot
