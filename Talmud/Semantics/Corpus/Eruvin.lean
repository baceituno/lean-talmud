import Talmud.Semantics.Status
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Shabbat
import Talmud.Semantics.BerachotAndTefillah

/-! Layer 2 consensus-verified halakhic theorems for Tractate Eruvin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 45 | Verified theorems: 134 -/

namespace Talmud.Semantics.Corpus.Eruvin

namespace Daf_6b
open Talmud.Semantics.Shabbat

/-- [Eruvin 6b:1] (mishnah, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אין מערבין רשות הרבים בכך -/
theorem eruvin_6b_no_eruv_reshut_harabim : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true true false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 6b:2] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חייבין עליה משום רשות הרבים -/
theorem eruvin_6b_jerusalem_doors_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid true true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 6b:4] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): כיצד מערבין מבואות המפולשין לרשות הרבים -/
theorem eruvin_6b_mavoi_eruv_effect : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_6b

namespace Daf_9a
open Talmud.Semantics.Shabbat

/-- [Eruvin 9a:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מקום שאין בו ארבעה על ארבעה, מותר לבני רשות הרבים ולבני רשות היחיד לכתף עליו -/
theorem eruvin_9a_makom_patur_permitted : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 9a:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): בין לחיים ותחת הקורה נידון ככרמלית -/
theorem eruvin_9a_karmelit_without_eruv_rabbinic : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 9a:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): תוך הפתח, צריך לחי אחר להתירו -/
theorem eruvin_9a_lechi_permits_karmelit : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true true false = ShabbatVerdict.permitted := by decide +kernel

end Daf_9a

namespace Daf_12b
open Talmud.Semantics.Shabbat

/-- [Eruvin 12b:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): מבוי שלא נשתתפו בו, הכשירו בלחי, הזורק לתוכו — חייב -/
theorem eruvin_12b_lechi_thrower_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 12b:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הכשירו בקורה — הזורק לתוכו פטור -/
theorem eruvin_12b_korah_thrower_not_torah_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.karmelit false true false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 12b:4] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בין עירבו ובין לא עירבו הזורק לתוכן חייב -/
theorem eruvin_12b_beraita_liable_regardless_of_eruv : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true true false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_12b

namespace Daf_20a
open Talmud.Semantics.Shabbat

/-- [Eruvin 20a:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): במה דברים אמורים שלא עירבו, אבל עירבו מותרין -/
theorem eruvin_20a_eruv_permits_karmelit_carry : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 20a:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הזורק לבין פסי הביראות חייב -/
theorem eruvin_20a_throwing_into_partitioned_area_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 20a:19] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא יעמוד אדם ברשות הרבים וישתה ברשות היחיד -/
theorem eruvin_20a_drinking_across_domains_incomplete_vs_complete : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.Shabbat

/-- [Eruvin 20b:8] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ונמלך עליהן והוציאן — פטור -/
theorem nimlach_without_initial_akirah_exempt : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 20b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): וקא מפיק מרשות היחיד לרשות הרבים -/
theorem abaye_trough_hotzaah_liable_with_complete_akirah : ∀ e : Bool, evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true e false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 20b:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): וקא מעייל מרשות הרבים לרשות היחיד -/
theorem hachnasah_public_to_private_liable_iff_complete : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_20b

namespace Daf_22a
open Talmud.Semantics.Shabbat

/-- [Eruvin 22a:21] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אילמלא דלתותיה ננעלות בלילה, חייבין עליה משום רשות הרבים -/
theorem jerusalem_without_doors_public_domain_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 22a:24] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אמרו לו: אין מערבין רשות הרבים בכך -/
theorem eruv_does_not_fix_public_domain : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true true false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 22a:20] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כאן הודיעך כוחן של מחיצות -/
theorem eruv_power_in_karmelit : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true true true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_22a

namespace Daf_22b
open Talmud.Semantics.Shabbat

/-- [Eruvin 22b:6] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אמר ליה: חייבין -/
theorem eruvin_22b_tel_public_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 22b:3] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): מעלות ומורדות שבארץ ישראל אין חייבין עליהן משום רשות הרבים -/
theorem eruvin_22b_maalot_not_torah_liable : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 22b:8] (beraita, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): ורשות היחיד לשבת -/
theorem eruvin_22b_courtyard_private_for_shabbat : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid true true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_22b

namespace Daf_24a
open Talmud.Semantics.Shabbat

/-- [Eruvin 24a:16] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אין מטלטלין בו אלא בארבע אמות -/
theorem eruvin_24a_rachaba_four_amot_only : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 24a:17] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אם פתח לו פתח — מותר לטלטל בכולו -/
theorem eruvin_24a_opening_permits_whole : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_24a

namespace Daf_28b
open Talmud.Semantics.BerachotAndTefillah

/-- [Eruvin 28b:4] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): כשות ״בורא פרי האדמה״, חזיז ״שהכל נהיה בדברו״ -/
theorem eruvin_28b_kishut_chaziz_blessings : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.groundProduce ≠ firstBlessingOf FoodBlessingCategory.meatFishDairyOther := by decide +kernel

/-- [Eruvin 28b:16] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): קור — רב יהודה אמר: ״בורא פרי האדמה״, ושמואל אמר: ״שהכל נהיה בדברו״ -/
theorem eruvin_28b_kor_yehuda_vs_shmuel : firstBlessingOf FoodBlessingCategory.groundProduce = FirstBeracha.haadamah ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ berachaPriority FirstBeracha.haadamah < berachaPriority FirstBeracha.shehakol := by decide +kernel

/-- [Eruvin 28b:19] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): הלכתא כוותיה דשמואל -/
theorem eruvin_28b_halacha_like_shmuel : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol ∧ firstBlessingOf FoodBlessingCategory.meatFishDairyOther ≠ FirstBeracha.haadamah := by decide +kernel

end Daf_28b

namespace Daf_33a
open Talmud.Semantics.Shabbat

/-- [Eruvin 33a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): עמוד תשעה ברשות הרבים, ורבים מכתפין עליו, וזרק ונח על גביו — חייב -/
theorem ulla_pillar_nine_public_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 33a:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אי דלית ביה ארבעה — מקום פטור הוא -/
theorem tree_less_than_four_makom_patur_permitted : ∀ a b c : Bool, evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur a b c false = ShabbatVerdict.permitted := by decide +kernel

end Daf_33a

namespace Daf_33b
open Talmud.Semantics.Shabbat

/-- [Eruvin 33b:6] (beraita, kernel=Shabbat, app_votes=2/3, stmt_votes=2/3): וזרק ונח על גביו — חייב -/
theorem yosi_tarsekal_throw_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 33b:7] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): הכא — לא הדרן מחיצתא -/
theorem no_hadran_mechitzata_exempt_top : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 33b:7] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): התם — הדרן מחיצתא -/
theorem hadran_vs_lo_hadran_distinction : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false ≠ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false := by decide +kernel

end Daf_33b

namespace Daf_35a
open Talmud.Semantics.Shabbat

/-- [Eruvin 35a:10] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אין ניטלין אלא לצורך תשמישן -/
theorem nechemia_vessels_only_for_use : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false := by decide +kernel

/-- [Eruvin 35a:9] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): כל הכלים ניטלין בשבת -/
theorem yosi_vessels_movable_but_not_stones : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by decide +kernel

end Daf_35a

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

namespace Daf_45a
open Talmud.Semantics.Shabbat

/-- [Eruvin 45a:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין יוצאין עליהם בכלי זיינן -/
theorem eruvin_45a_weapons_money_only_liable : evaluateCarry .reshutHayachid .reshutHarabim true true false false = .torahLiable := by decide +kernel

/-- [Eruvin 45a:13] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): באו על עסקי נפשות — יוצאין עליהן בכלי זיינן, ומחללין עליהן את השבת -/
theorem eruvin_45a_lives_at_stake_desecrate : ∀ s : ShabbatShitta, evaluateMelacha s .standardIntended true = .requiredPikuachNefesh ∧ evaluateMelacha s .standardIntended false = .torahLiable := by intro s; cases s <;> exact ⟨rfl, rfl⟩

/-- [Eruvin 45a:14] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ובעיר הסמוכה לספר, אפילו לא באו על עסקי נפשות אלא על עסקי תבן וקש -/
theorem eruvin_45a_border_city_weapons_required : evaluateCarry .reshutHayachid .reshutHarabim true true false true = .requiredPikuachNefesh ∧ evaluateCarry .reshutHayachid .reshutHarabim true true false false ≠ .requiredPikuachNefesh := by decide +kernel

end Daf_45a

namespace Daf_51a
open Talmud.Semantics.Shabbat

/-- [Eruvin 51a:15] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): המעביר ארבע אמות ברשות הרבים -/
theorem eruvin_51a_carry_four_amot_full_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 51a:15] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אינו חייב עד שמעביר הן ואלכסונן -/
theorem eruvin_51a_carry_incomplete_not_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 51a:15] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המעביר ארבע אמות ברשות הרבים אינו חייב -/
theorem eruvin_51a_carry_less_than_four_permitted : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_51a

namespace Daf_64b
open Talmud.Semantics.Status

/-- [Eruvin 64b:11] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): ולמדנו שאין מפירין נדרים לא רכוב ולא מהלך ולא עומד, אלא יושב -/
theorem hatarah_never_violates_eruvin_64b : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Eruvin 64b:9] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): בא אחד לישאל על נדרו -/
theorem hatarah_vs_hafarah_timeline_eruvin_64b : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

/-- [Eruvin 64b:10] (beraita, kernel=Status, app_votes=2/3, stmt_votes=1/3): והתיר לו נדרו -/
theorem hafarah_prospective_after_cancel_eruvin_64b : ∀ c a : Nat, c ≤ a → violatesVow CancelMode.hafarah c a = false := by intro c a h; show decide (a < c) = false; exact decide_eq_false (by omega)

end Daf_64b

namespace Daf_67b
open Talmud.Semantics.Shabbat

/-- [Eruvin 67b:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק לתוכו חייב -/
theorem eruvin_67b_throw_into_enclosure_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 67b:8] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והא מכרמלית לכרמלית קא מטלטל -/
theorem eruvin_67b_karmelit_to_karmelit_not_four_amot_permitted : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 67b:12] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אין מטלטלין בו אלא בארבע אמות -/
theorem eruvin_67b_karmelit_four_amot_limit : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 67b:12] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין מטלטלין מרשות היחיד לכרמלית -/
theorem eruvin_67b_private_to_karmelit_prohibited : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_67b

namespace Daf_68a
open Talmud.Semantics.Shabbat

/-- [Eruvin 68a:5] (beraita, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אחד מבני מבוי שביקש יין ושמן, ולא נתנו לו — בטל השתוף -/
theorem eruvin_68a_shituf_annulled_carry : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false false true false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 68a:11] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): ההוא ינוקא דאישתפוך חמימיה -/
theorem eruvin_68a_child_hot_water_pikuach_nefesh : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_68a

namespace Daf_71b
open Talmud.Semantics.Status

/-- [Eruvin 71b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): רבי אליעזר בן תדאי סבר: אין ברירה, ורבנן סברי: יש ברירה -/
theorem eruvin_71b_bereirah_dispute : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 71b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ורבנן סברי: יש ברירה -/
theorem eruvin_71b_rabbanan_bereirah_everywhere : ∀ l : LawLevel, bereirahValid BereirahShitta.yeshBereirah l = true := by intro l; cases l <;> rfl

/-- [Eruvin 71b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי אליעזר בן תדאי סבר: אין ברירה -/
theorem eruvin_71b_never_implies_ein : ∀ l : LawLevel, bereirahValid BereirahShitta.neverBereirah l = true → bereirahValid BereirahShitta.einBereirah l = true := by intro l h; simp [bereirahValid] at h

end Daf_71b

namespace Daf_77a
open Talmud.Semantics.Shabbat

/-- [Eruvin 77a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מקום שאין בו ארבעה על ארבעה — מותר לבני רשות הרבים ולבני רשות היחיד לכתף עליו -/
theorem eruvin_77a_makom_patur_permitted : evaluateCarry .reshutHarabim .makomPatur false true false false = .permitted ∧ evaluateCarry .reshutHayachid .makomPatur false true false false = .permitted := by decide +kernel

/-- [Eruvin 77a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ובלבד שלא יחליפו -/
theorem eruvin_77a_exchange_torah_liable : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

/-- [Eruvin 77a:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הכא במאי עסקינן — ברשויות דרבנן -/
theorem eruvin_77a_rabbinic_domain_prohibition : evaluateCarry .karmelit .reshutHayachid false true false false = .rabbinicProhibition := by decide +kernel

end Daf_77a

namespace Daf_79b
open Talmud.Semantics.Shabbat

/-- [Eruvin 79b:14] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): עושין מדורה לחיה בשבת -/
theorem eruvin_79b_fire_for_woman_in_childbirth : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Eruvin 79b:16] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הקיז דם ונצטנן — עושין לו מדורה בשבת -/
theorem eruvin_79b_fire_for_bloodletting_pikuach : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Eruvin 79b:4] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שניהן אסורין -/
theorem eruvin_79b_carry_forbidden_without_eruv : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false true false = ShabbatVerdict.permitted := by decide +kernel

end Daf_79b

namespace Daf_82a
open Talmud.Semantics.Status

/-- [Eruvin 82a:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה אין ברירה -/
theorem eruvin_82a_no_bereirah_even_rabbinic : ∀ lvl : LawLevel, bereirahValid BereirahShitta.neverBereirah lvl = false := by intro l; cases l <;> rfl

/-- [Eruvin 82a:13] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): דאי יש ברירה — תיגלי מילתא למפרע -/
theorem eruvin_82a_yesh_bereirah_would_apply_rabbinic : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Eruvin 82a:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): שמעת מינה אין ברירה, דאי יש ברירה -/
theorem eruvin_82a_yesh_vs_never_bereirah_differ : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

end Daf_82a

namespace Daf_85b
open Talmud.Semantics.Shabbat

/-- [Eruvin 85b:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקום שאין בו ארבע על ארבע — מותר לבני רשות הרבים -/
theorem eruvin_85b_makom_patur_permitted : evaluateCarry .reshutHarabim .makomPatur false true false false = .permitted ∧ evaluateCarry .reshutHayachid .makomPatur false true false false = .permitted := by decide +kernel

/-- [Eruvin 85b:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רשויות דאורייתא, הכא — רשויות דרבנן -/
theorem eruvin_85b_torah_vs_rabbinic_domains : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .karmelit false true false false = .rabbinicProhibition := by decide +kernel

end Daf_85b

namespace Daf_87a
open Talmud.Semantics.Shabbat

/-- [Eruvin 87a:18] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקום שאין בו ארבעה על ארבעה — מותר לבני רשות היחיד ולבני רשות הרבים לכתף עליו -/
theorem eruvin_87a_small_place_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false false false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur true true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 87a:18] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ובלבד שלא יחליפו -/
theorem eruvin_87a_exchange_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 87a:19] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): התם רשויות דאורייתא -/
theorem eruvin_87a_torah_domains_vs_karmelit : (∀ e : Bool, evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true e false = ShabbatVerdict.torahLiable) ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_87a

namespace Daf_87b
open Talmud.Semantics.Shabbat

/-- [Eruvin 87b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקום שאין בו ארבעה על ארבעה -/
theorem makom_patur_carry_permitted : evaluateCarry .reshutHarabim .makomPatur false true false false = .permitted ∧ evaluateCarry .reshutHayachid .makomPatur false true false false = .permitted := by decide +kernel

/-- [Eruvin 87b:15] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין ממלאין הימנה בשבת -/
theorem gezuztra_karmelit_needs_eruv : evaluateCarry .reshutHayachid .karmelit false true false false = .rabbinicProhibition ∧ evaluateCarry .reshutHayachid .karmelit false true true false = .permitted := by decide +kernel

/-- [Eruvin 87b:1] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הכא רשויות דרבנן -/
theorem karmelit_rabbinic_only : evaluateCarry .karmelit .karmelit true true false false = .rabbinicProhibition ∧ evaluateCarry .karmelit .karmelit true true true false = .permitted := by decide +kernel

end Daf_87b

namespace Daf_90a
open Talmud.Semantics.Shabbat

/-- [Eruvin 90a:2] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כרמלית ורשות היחיד קא מיבעיא ליה -/
theorem eruvin_90a_karmelit_to_yachid_no_eruv : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false false true false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 90a:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רב אמר: מותר לטלטל בכולו, ושמואל אמר: אין מטלטלין בו אלא בארבע -/
theorem eruvin_90a_karmelit_four_amot_eruv : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 90a:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): התם לא מינכרא מחיצתא -/
theorem eruvin_90a_enclosed_yachid_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid true true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid true true false true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_90a

namespace Daf_90b
open Talmud.Semantics.Shabbat

/-- [Eruvin 90b:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אין מטלטלין בה אלא בארבע -/
theorem shmuel_beyond_four_amot_prohibited : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 90b:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין מטלטלין בה אלא בארבע -/
theorem shmuel_within_four_amot_permitted : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 90b:5] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מותר לטלטל בכולה -/
theorem rav_whole_area_permitted_with_eruv : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false true false = ShabbatVerdict.permitted := by decide +kernel

end Daf_90b

namespace Daf_91b
open Talmud.Semantics.Shabbat

/-- [Eruvin 91b:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אסור להכניס ולהוציא מחצר למבוי ומן המבוי לחצר -/
theorem eruvin_91b_courtyard_mavoi_no_eruv_forbidden : evaluateCarry .reshutHayachid .karmelit false false false false = .rabbinicProhibition ∧ evaluateCarry .karmelit .reshutHayachid false false false false = .rabbinicProhibition := by decide +kernel

/-- [Eruvin 91b:7] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): טעמא דלא עירבו, הא עירבו — לא -/
theorem eruvin_91b_with_eruv_permitted : evaluateCarry .reshutHayachid .karmelit false false true false = .permitted ∧ evaluateCarry .karmelit .reshutHayachid false false true false = .permitted := by decide +kernel

/-- [Eruvin 91b:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מותר לטלטלן בחצר -/
theorem eruvin_91b_within_courtyard_permitted : evaluateCarry .reshutHayachid .reshutHayachid false false false false = .permitted := by decide +kernel

/-- [Eruvin 91b:11] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מבוי שלא נשתתפו בו — אין מטלטלין אלא בארבע אמות -/
theorem eruvin_91b_mavoi_no_shituf_four_amot : evaluateCarry .karmelit .karmelit true false false false = .rabbinicProhibition ∧ evaluateCarry .karmelit .karmelit false false false false = .permitted := by decide +kernel

end Daf_91b

namespace Daf_94a
open Talmud.Semantics.Shabbat

/-- [Eruvin 94a:8] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חייב, דברי רבי אליעזר -/
theorem eliezer_breached_courtyard_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 94a:9] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): פטור, מפני שהיא ככרמלית -/
theorem sages_breached_courtyard_karmelit_both_directions : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 94a:9] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): וחכמים אומרים: מתוכה לרשות הרבים או מרשות הרבים לתוכה -/
theorem eliezer_sages_dispute_breached_courtyard : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false ≠ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false := by decide +kernel

end Daf_94a

namespace Daf_95a
open Talmud.Semantics.Shabbat

/-- [Eruvin 95a:13] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): מטלטלין תחתיהן בשבת, דברי רבי יהודה -/
theorem karmelit_carry_needs_eruv : evaluateCarry .karmelit .karmelit true true false false = .rabbinicProhibition ∧ evaluateCarry .karmelit .karmelit true true true false = .permitted := by decide +kernel

/-- [Eruvin 95a:14] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): מערבין למבוי המפולש -/
theorem mavoi_mefulash_eruv_effect : evaluateCarry .reshutHayachid .karmelit false true true false = .permitted ∧ evaluateCarry .reshutHayachid .karmelit false true false false = .rabbinicProhibition := by decide +kernel

/-- [Eruvin 95a:16] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אין מערבין רשות הרבים בכך -/
theorem eruv_does_not_help_reshut_harabim : evaluateCarry .reshutHayachid .reshutHarabim false true true false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

end Daf_95a

namespace Daf_96b
open Talmud.Semantics.Mitzvot

/-- [Eruvin 96b:3] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אחד האיש ואחד האשה -/
theorem tefillin_man_woman_same : mitzvahObligates ⟨.positive, .prayerAndBlessings, false, false, false, false, false, .none⟩ ⟨true, false, false, false, false⟩ = mitzvahObligates ⟨.positive, .prayerAndBlessings, false, false, false, false, false, .none⟩ ⟨true, true, false, false, false⟩ := by decide +kernel

/-- [Eruvin 96b:2] (kushya, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מי איכא למאן דאמר רגל לאו מצות עשה שהזמן גרמא הוא -/
theorem timebound_pilgrimage_would_exempt_woman : mitzvahObligates ⟨.positive, .shabbatAndMoed, true, false, false, true, false, .none⟩ ⟨true, true, false, false, true⟩ = false ∧ mitzvahObligates ⟨.positive, .shabbatAndMoed, false, false, false, true, false, .none⟩ ⟨true, true, false, false, true⟩ = true := by decide +kernel

/-- [Eruvin 96b:4] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): וכל מצות עשה שאין הזמן גרמא נשים חייבות -/
theorem non_timebound_positive_obligates_adult_woman : ∀ s : ObligationSubject, s.isAdult = true → s.isWoman = true → mitzvahObligates ⟨.positive, .prayerAndBlessings, false, false, false, false, false, .none⟩ s = true := by intro ⟨a, w, k, l, t⟩ h1 h2; simp_all [mitzvahObligates]

end Daf_96b

namespace Daf_97b
open Talmud.Semantics.Shabbat

/-- [Eruvin 97b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): פחות מארבע אמות עדיף -/
theorem eruvin_97b_less_than_four_amot_permitted : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 97b:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואתי לאתויינהו ארבע אמות ברשות הרבים -/
theorem eruvin_97b_four_amot_public_torah_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 97b:21] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): איסקופה רשות היחיד וקמה רשות הרבים -/
theorem eruvin_97b_threshold_private_to_public : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_97b

namespace Daf_98a
open Talmud.Semantics.Shabbat

/-- [Eruvin 98a:7] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): אתי לידי חיוב חטאת -/
theorem eruvin_98a_harabim_to_yachid_chatat : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 98a:5] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הכא באיסקופה כרמלית עסקינן -/
theorem eruvin_98a_karmelit_rabbinic_vs_harabim_torah : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 98a:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): המעביר חפץ מתחלת ארבע לסוף ארבע -/
theorem eruvin_98a_rava_four_amot_harabim : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_98a

namespace Daf_98b
open Talmud.Semantics.Shabbat

/-- [Eruvin 98b:13] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ובלבד שלא יוציא חוץ מארבע אמות -/
theorem eruvin_98b_four_amot_limit : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 98b:11] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקום פטור הוא -/
theorem eruvin_98b_makom_patur_permitted : evaluateCarry ShabbatDomain.makomPatur ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur true true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 98b:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אלא דמפיק לרשות היחיד, פשיטא -/
theorem eruvin_98b_ziz_private_vs_public : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_98b

namespace Daf_99a
open Talmud.Semantics.Shabbat

/-- [Eruvin 99a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המעביר חפץ מתחילת ארבע לסוף ארבע -/
theorem rava_carry_four_amot_public_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 99a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): השתין ורק — חייב חטאת -/
theorem rav_yosef_private_to_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 99a:3] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דילמא אם הוציא — פטור אבל אסור -/
theorem incomplete_akirah_hanachah_patur_aval_assur : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 99a:21] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כרמלית, מאי -/
theorem karmelit_to_public_without_eruv_rabbinic : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_99a

namespace Daf_99b
open Talmud.Semantics.Shabbat

/-- [Eruvin 99b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מפני שהוא כמוציא מרשות לרשות -/
theorem eruvin_99b_pipe_four_by_four_carry_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 99b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם יש בצינור ארבעה על ארבעה — אסור -/
theorem eruvin_99b_small_pipe_makom_patur_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 99b:14] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): קא מטלטל מרשות היחיד לרשות היחיד דרך רשות הרבים -/
theorem eruvin_99b_through_public_both_directions_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_99b

namespace Daf_100b
open Talmud.Semantics.Shabbat

/-- [Eruvin 100b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אסור לאדם שיהלך על גבי עשבים בשבת -/
theorem walk_on_grass_forbidden_rYehudah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 100b:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מותר לילך על גבי עשבים בשבת -/
theorem walk_on_grass_shittot_differ : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Eruvin 100b:13] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): והאידנא דקיימא לן כרבי שמעון, כולהו שרי -/
theorem halakha_rShimon_grass_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

end Daf_100b

namespace Daf_101a
open Talmud.Semantics.Shabbat

/-- [Eruvin 101a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא יעמוד אדם ברשות היחיד ויפתח ברשות הרבים -/
theorem eruvin_101a_yachid_to_harabim_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 101a:15] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): וכן לא יעמוד ברשות היחיד ויפתח בכרמלית -/
theorem eruvin_101a_yachid_to_karmelit_rabbinic : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 101a:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חייבין עליה משום רשות הרבים -/
theorem eruvin_101a_jerusalem_harabim_vs_karmelit : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition ∧ ShabbatVerdict.torahLiable ≠ ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_101a

namespace Daf_101b
open Talmud.Semantics.Shabbat

/-- [Eruvin 101b:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אי דלית ביה ארבעה, מקום פטור הוא -/
theorem eruvin_101b_lock_less_than_four_is_makom_patur : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.makomPatur false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Eruvin 101b:8] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): והא קא מטלטל מכרמלית לרשות היחיד -/
theorem eruvin_101b_karmelit_to_yachid_without_eruv_prohibited : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Eruvin 101b:6] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מפני שהוא כמוציא מרשות לרשות -/
theorem eruvin_101b_window_four_by_four_like_transfer_between_domains : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 101b:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מותר לבני רשות הרבים ולבני רשות היחיד לכתף עליו -/
theorem eruvin_101b_rav_dimi_makom_patur_permitted_to_both : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false false false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false false false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_101b

namespace Daf_102b
open Talmud.Semantics.Shabbat

/-- [Eruvin 102b:6] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם תקע — חייב חטאת -/
theorem toke_a_chayav_chatat_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Eruvin 102b:10] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ואם מירח — חייב חטאת -/
theorem mimareach_chatat_all_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> rfl

/-- [Eruvin 102b:7] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם החזיר חייב חטאת -/
theorem hechzir_bor_not_merely_rabbinic : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false ≠ ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false ≠ ShabbatVerdict.permitted := by decide +kernel

end Daf_102b

end Talmud.Semantics.Corpus.Eruvin
