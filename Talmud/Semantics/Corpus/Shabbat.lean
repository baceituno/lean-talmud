import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Shabbat.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 128 | Verified theorems: 379 -/

namespace Talmud.Semantics.Corpus.Shabbat

namespace Daf_2a
open Talmud.Semantics.Shabbat

/-- [Shabbat 2a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): העני חייב ובעל הבית פטור -/
theorem ani_liable_baal_habayit_not_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 2a:4] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בעל הבית חייב והעני פטור -/
theorem baal_habayit_liable_ani_not_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 2a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): שניהם פטורין -/
theorem both_not_torah_liable_incomplete_transfer : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false ≠ ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

end Daf_2a

namespace Daf_2b
open Talmud.Semantics.Shabbat

/-- [Shabbat 2b:11] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מרשות הרבים לרשות היחיד -/
theorem hachnasah_harabim_to_hayachid_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 2b:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שתים דהוצאה ושתים דהכנסה -/
theorem hotzaah_and_hachnasah_both_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 2b:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תני חיובי ופטורי -/
theorem chiyuvei_vs_peturei_carry : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_2b

namespace Daf_3a
open Talmud.Semantics.Shabbat

/-- [Shabbat 3a:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שנים ועשו אותה — פטורין -/
theorem yachid_chayav_shenayim_patur : (∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha s MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition) := by intro s; cases s <;> decide

/-- [Shabbat 3a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כל פטורי דשבת פטור אבל אסור -/
theorem shenayim_patur_aval_assur : (∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.permitted ∧ evaluateMelacha s MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.torahLiable) := by intro s; cases s <;> decide

/-- [Shabbat 3a:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אמר ליה: חייב, ואינו דומה לידו -/
theorem carry_out_complete_akirah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_3a

namespace Daf_3b
open Talmud.Semantics.Shabbat

/-- [Shabbat 3b:2] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): היה טעון אוכלין ומשקין מבעוד יום, והוציאן לחוץ משחשיכה — חייב -/
theorem carry_out_after_dark_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 3b:4] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ידו של אדם, מהו שתעשה ככרמלית -/
theorem hand_as_karmelit_rabbinic_without_eruv : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 3b:5] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תני חדא אסור להחזירה, ותני אידך מותר להחזירה -/
theorem hand_karmelit_vs_not_dispute : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.makomPatur ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.Shabbat

/-- [Shabbat 4a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מהו להחזירה לאותה חצר? אמר ליה: מותר -/
theorem return_same_courtyard_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 4a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לחצר אחרת מהו? אמר ליה: אסור -/
theorem other_courtyard_without_complete_act_forbidden : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 4a:10] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): והא בעינן עקירה והנחה מעל גבי מקום ארבעה על ארבעה -/
theorem poor_man_liable_only_with_complete_akirah_hanachah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_4a

namespace Daf_4b
open Talmud.Semantics.Shabbat

/-- [Shabbat 4b:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אחת משום הוצאה, ואחת משום הכנסה -/
theorem rabbi_two_liabilities_hotzaah_hachnasah : evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

/-- [Shabbat 4b:1] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): קלוטה כמי שהונחה דמיא -/
theorem klutah_as_placed_complete_vs_incomplete : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 4b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל למעלה מעשרה דברי הכל פטור -/
theorem above_ten_exempt_all_agree : evaluateCarry .reshutHayachid .makomPatur false true false false = .permitted ∧ evaluateCarry .reshutHarabim .makomPatur false true false false = .permitted := by decide +kernel

end Daf_4b

namespace Daf_5a
open Talmud.Semantics.Shabbat

/-- [Shabbat 5a:8] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מרשות היחיד לרשות היחיד קא מפיק -/
theorem private_to_private_hand_permitted : evaluateCarry .reshutHayachid .reshutHayachid false true false false = .permitted ∧ evaluateCarry .reshutHayachid .reshutHayachid false true true false = .permitted := by decide +kernel

/-- [Shabbat 5a:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): זרק חפץ ונח בתוך ידו של חבירו — חייב -/
theorem throw_into_hand_liable_only_if_complete : evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable ∧ evaluateCarry .reshutHarabim .reshutHayachid false false false false ≠ .torahLiable := by decide +kernel

/-- [Shabbat 5a:17] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הכניס ידו לתוך חצר חבירו וקיבל מי גשמים והוציא — חייב -/
theorem hand_out_of_courtyard_liable : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false true true false = .torahLiable := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.Shabbat

/-- [Shabbat 5b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המוציא מחנות לפלטיא דרך סטיו -/
theorem shop_to_plaza_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 5b:9] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ובן עזאי פוטר -/
theorem ben_azzai_incomplete_akirah_differs : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false ≠ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false := by decide +kernel

/-- [Shabbat 5b:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שלא היתה עקירה משעה ראשונה לכך -/
theorem no_initial_akirah_not_torah_liable : ∀ b : Bool, evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false b false false = ShabbatVerdict.torahLiable → b = true := by decide +kernel

end Daf_5b

namespace Daf_6a
open Talmud.Semantics.Shabbat

/-- [Shabbat 6a:11] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם הוציא והכניס בשוגג — חייב חטאת -/
theorem carry_yachid_to_rabim_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 6a:12] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם הוציא והכניס פטור -/
theorem carry_karmelit_to_rabim_not_torah : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 6a:2] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אי מנח ליה בסטיו מקום פטור הוא -/
theorem carry_into_makom_patur_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 6a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כי מנח ליה בסוף ארבע אמות חייב -/
theorem carry_four_amot_in_rabim : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_6a

namespace Daf_6b
open Talmud.Semantics.Shabbat

/-- [Shabbat 6b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אם הוציא והכניס בשוגג -/
theorem hotzaah_private_to_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 6b:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אינן לא כרשות היחיד ולא כרשות הרבים -/
theorem karmelit_to_public_only_rabbinic : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 6b:11] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לפי שאינה רשות הרבים -/
theorem karmelit_differs_from_public_with_eruv : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true true false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 6b:8] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבות מלאכות ארבעים חסר אחת -/
theorem avot_melachot_thirty_nine : allMelachot.length = 39 := by decide +kernel

end Daf_6b

namespace Daf_7a
open Talmud.Semantics.Shabbat

/-- [Shabbat 7a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק לתוכו חייב -/
theorem ulla_karpef_thrower_liable : evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

/-- [Shabbat 7a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כי כרמלית דמי -/
theorem rav_dimi_karmelit_rabbinic : evaluateCarry .reshutHarabim .karmelit false true false false = .rabbinicProhibition ∧ evaluateCarry .reshutHayachid .karmelit false true false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 7a:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אפילו גבוה מאה אמה -/
theorem rav_chisda_reshut_hayachid_to_sky : evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable ∧ evaluateCarry .reshutHarabim .reshutHayachid false true false true = .requiredPikuachNefesh := by decide +kernel

end Daf_7a

namespace Daf_7b
open Talmud.Semantics.Shabbat

/-- [Shabbat 7b:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מקום פטור בעלמא הוא -/
theorem shabbat_7b_makom_patur_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 7b:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): למעלה מעשרה טפחים — כזורק באויר -/
theorem shabbat_7b_above_ten_like_air : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur true true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 7b:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): למטה מעשרה טפחים — כזורק בארץ -/
theorem shabbat_7b_below_ten_like_ground : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 7b:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מפני שרשות היחיד עולה עד לרקיע -/
theorem shabbat_7b_rav_chisda_reshut_hayachid_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_7b

namespace Daf_8a
open Talmud.Semantics.Shabbat

/-- [Shabbat 8a:6] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): וזרק ונח על גביו — חייב -/
theorem ulla_pillar_nine_liable : evaluateCarry .reshutHarabim .reshutHarabim true true false false = .torahLiable := by decide +kernel

/-- [Shabbat 8a:6] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): משלשה ועד תשעה — לא מדרס דרסי ליה ולא כתופי מכתפי -/
theorem ulla_pillar_three_to_nine_makom_patur : evaluateCarry .reshutHarabim .makomPatur true true false false = .permitted := by decide +kernel

/-- [Shabbat 8a:1] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): ורבנן סברי לא אמרינן -/
theorem rabbi_vs_rabanan_branch_domain : evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable ∧ evaluateCarry .reshutHarabim .reshutHarabim false true false false = .permitted := by decide +kernel

end Daf_8a

namespace Daf_8b
open Talmud.Semantics.Shabbat

/-- [Shabbat 8b:11] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הא מפיק מרשות היחיד לרשות הרבים -/
theorem askufa_reshut_harabim_takes_from_homeowner_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 8b:12] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הא קא מעייל מרשות הרבים לרשות היחיד -/
theorem askufa_reshut_hayachid_takes_from_poor_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 8b:13] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): סוף סוף איסורא מיהא איתא -/
theorem askufa_karmelit_still_rabbinic_prohibition : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 8b:14] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מקום שאין בו ארבעה על ארבעה טפחים -/
theorem askufa_makom_patur_permitted_both_sides : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_8b

namespace Daf_9a
open Talmud.Semantics.Shabbat

/-- [Shabbat 9a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אסקופה משמשת שתי רשויות -/
theorem askufa_open_door_like_inside : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 9a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): פתח נעול — כלחוץ -/
theorem askufa_closed_door_like_outside : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 9a:3] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תוך הפתח צריך לחי אחר להתירו -/
theorem doorway_needs_lechi_to_permit : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true true false = ShabbatVerdict.permitted := by decide +kernel

end Daf_9a

namespace Daf_11a
open Talmud.Semantics.Shabbat

/-- [Shabbat 11a:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא יצא החייט במחטו סמוך לחשכה, שמא ישכח ויצא -/
theorem tailor_needle_forgets_and_carries : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 11a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא יעמוד אדם ברשות היחיד וישתה ברשות הרבים, ברשות הרבים וישתה ברשות היחיד -/
theorem drinking_across_domains_both_directions_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 11a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל אם הכניס ראשו ורובו למקום שהוא שותה — מותר -/
theorem head_and_majority_in_drinking_domain_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_11a

namespace Daf_11b
open Talmud.Semantics.Shabbat

/-- [Shabbat 11b:2] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): איבעיא להו: כרמלית מאי? -/
theorem karmelit_carry_rabbinic_without_eruv : evaluateCarry .reshutHayachid .karmelit false true false false = .rabbinicProhibition ∧ evaluateCarry .karmelit .reshutHayachid false true false false = .rabbinicProhibition ∧ evaluateCarry .reshutHayachid .karmelit false true true false = .permitted := by decide +kernel

/-- [Shabbat 11b:7] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אומן דרך אומנתו — חייב -/
theorem craftsman_normal_manner_liable_vs_unusual : evaluateMelacha .rYehudah .standardIntended false = .torahLiable ∧ evaluateMelacha .rYehudah .shinui false = .rabbinicProhibition ∧ evaluateMelacha .rYehudah .standardIntended false ≠ evaluateMelacha .rYehudah .shinui false := by decide +kernel

/-- [Shabbat 11b:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא קשיא: הא רבי מאיר, הא רבי יהודה -/
theorem exempt_but_forbidden_vs_chatat_carry : evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition ∧ evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false ≠ evaluateCarry .reshutHayachid .reshutHarabim false true false false := by decide +kernel

end Daf_11b

namespace Daf_17a
open Talmud.Semantics.Authority

/-- [Shabbat 17a:6] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): וגזור שמאי והלל ולא קבלו מינייהו -/
theorem shabbat17a_unspread_decree_repealable : actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .rambam ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true := by decide +kernel

/-- [Shabbat 17a:6] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): ואתו תלמידייהו גזור וקבלו מינייהו -/
theorem shabbat17a_spread_decree_entrenched : actionLawful .rambam ⟨2, 2⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false ∧ actionLawful .rambam ⟨3, 3⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨3, 3⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

/-- [Shabbat 17a:2] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): אני אתקן שיהו דברי חכמים קיימים -/
theorem shabbat17a_akiva_bypass_without_repeal : hasLawfulBypass .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true ∧ actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

end Daf_17a

namespace Daf_19b
open Talmud.Semantics.Shabbat

/-- [Shabbat 19b:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): וקמיפלגי בפלוגתא דרבי יהודה ורבי שמעון -/
theorem shabbat_19b_nolad_yehudah_vs_shimon : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 19b:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רב אסר, ושמואל אמר: מותר -/
theorem shabbat_19b_rav_shmuel_for_its_space : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forItsSpace = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true := by decide +kernel

/-- [Shabbat 19b:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ותרנגולת לביצתה -/
theorem shabbat_19b_nolad_no_need_both_forbid : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.noNeed = false := by decide +kernel

end Daf_19b

namespace Daf_21b
open Talmud.Semantics.Moed

/-- [Shabbat 21b:5] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): בית שמאי אומרים: יום ראשון מדליק שמנה, מכאן ואילך פוחת והולך -/
theorem shammai_chanukah_decreasing : chanukahLights YomTovShitta.beitShammai 1 = 8 ∧ chanukahLights YomTovShitta.beitShammai 2 = 7 ∧ chanukahLights YomTovShitta.beitShammai 8 = 1 := by decide +kernel

/-- [Shabbat 21b:5] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): ובית הלל אומרים: יום ראשון מדליק אחת, מכאן ואילך מוסיף והולך -/
theorem hillel_chanukah_increasing : chanukahLights YomTovShitta.beitHillel 1 = 1 ∧ chanukahLights YomTovShitta.beitHillel 2 = 2 ∧ chanukahLights YomTovShitta.beitHillel 8 = 8 := by decide +kernel

/-- [Shabbat 21b:5] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מכאן ואילך מוסיף והולך -/
theorem hillel_shammai_complementary : ∀ n, n < 9 → 1 ≤ n → chanukahLights YomTovShitta.beitHillel n + chanukahLights YomTovShitta.beitShammai n = 9 := by decide +kernel

end Daf_21b

namespace Daf_22a
open Talmud.Semantics.Moed

/-- [Shabbat 22a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): נר של חנוכה שהניחה למעלה מעשרים אמה -/
theorem sukkah_above_twenty_amot_chachamim_vs_ryehudah : sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Shabbat 22a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): נר של חנוכה שהניחה למעלה מעשרים אמה -/
theorem sukkah_twenty_amot_boundary_chachamim : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_22a

namespace Daf_25a
open Talmud.Semantics.Deontic

/-- [Shabbat 25a:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה את לא תעשה ועשה -/
theorem shabbat_25a_aseh_not_override_double : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Shabbat 25a:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קדש חמור — לא כל שכן -/
theorem shabbat_25a_kodesh_chamur_than_simple : Severity.torahSimple.rank < Severity.torahKaret.rank := by decide +kernel

/-- [Shabbat 25a:7] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): תרומה לא ממעיטנא -/
theorem shabbat_25a_teruma_capital_over_karet : Severity.torahKaret.rank < Severity.torahCapital.rank := by decide +kernel

end Daf_25a

namespace Daf_29a
open Talmud.Semantics.Shabbat

/-- [Shabbat 29a:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דברי רבי יהודה. ורבי שמעון מתיר -/
theorem yehudah_shimon_nolad_dispute : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 29a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): והוה ליה נולד, ואסור -/
theorem yehudah_nolad_forbidden_all_purposes : ∀ p : MovePurpose, canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad p = false := by intro p; cases p <;> rfl

/-- [Shabbat 29a:4] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דמעיקרא כלי והשתא שבר כלי -/
theorem vessel_movable_but_nolad_not_under_yehudah : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false := by decide +kernel

end Daf_29a

namespace Daf_29b
open Talmud.Semantics.Shabbat

/-- [Shabbat 29b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רבי שמעון אומר גורר אדם מטה כסא וספסל -/
theorem shimon_drag_bench_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 29b:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אימר דאמר רבי שמעון בגדולים דלא אפשר -/
theorem yehudah_shimon_dispute_davar_sheino_mitkaven : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Shabbat 29b:12] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כחס על הנר, כחס על השמן, כחס על הפתילה — חייב -/
theorem extinguish_to_save_lamp_liable_vs_fear_exempt : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_29b

namespace Daf_31b
open Talmud.Semantics.Shabbat

/-- [Shabbat 31b:6] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): אי כרבי יהודה סבירא ליה, אפילו בהנך נמי ליחייב -/
theorem rYehudah_einah_tzrichah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 31b:6] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ואי כרבי שמעון סבירא ליה, פתילה נמי ליפטר -/
theorem rShimon_einah_tzrichah_rabbinic_only : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 31b:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לעולם כרבי יהודה סבירא ליה -/
theorem yehudah_shimon_differ_on_einah_tzrichah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false := by decide +kernel

/-- [Shabbat 31b:8] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דקא מתקן מנא -/
theorem rShimon_wick_repairs_vessel_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_31b

namespace Daf_35b
open Talmud.Semantics.Shabbat

/-- [Shabbat 35b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): חייב חטאת ממה נפשך -/
theorem bein_hashmashot_melacha_liable_either_way : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 35b:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הואיל וראוי לגמע בו מים -/
theorem shofar_individual_fit_for_use_movable : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false := by decide +kernel

/-- [Shabbat 35b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שופר מיטלטל וחצוצרות אינם מיטלטלין -/
theorem shofar_movable_trumpets_not_movable : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by intro s; cases s <;> decide

end Daf_35b

namespace Daf_41b
open Talmud.Semantics.Shabbat

/-- [Shabbat 41b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): רבי שמעון היא, דאמר: דבר שאין מתכוין — מותר -/
theorem shabbat_41b_rshimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 41b:2] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ורבי יהודה היא, דאמר דבר שאין מתכוין אסור -/
theorem shabbat_41b_ryehudah_davar_sheino_mitkaven_forbidden : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 41b:2] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא יתן לתוכו מים כל עיקר, מפני שמצרף -/
theorem shabbat_41b_davar_sheino_mitkaven_machloket : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_41b

namespace Daf_42a
open Talmud.Semantics.Shabbat

/-- [Shabbat 42a:3] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בדבר שאין מתכוין סבר לה כרבי שמעון -/
theorem shmuel_davar_sheeino_mitkaven_rshimon_permits : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 42a:3] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): במלאכה שאינה צריכה לגופה סבר לה כרבי יהודה -/
theorem shmuel_einah_tzrichah_rYehudah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 42a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): קוץ ברשות הרבים מוליכו פחות פחות מארבע אמות -/
theorem ravina_thorn_public_domain_less_than_four_amot : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_42a

namespace Daf_42b
open Talmud.Semantics.Shabbat

/-- [Shabbat 42b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל כופה עליה כלי שלא תשבר -/
theorem cover_vessel_to_protect_permitted : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.toProtectFromLoss = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.toProtectFromLoss = true := by decide +kernel

/-- [Shabbat 42b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין נותנין כלי תחת תרנגולת לקבל ביצתה -/
theorem no_vessel_under_hen_for_nolad_egg : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.toProtectFromLoss = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.toProtectFromLoss = false := by decide +kernel

/-- [Shabbat 42b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ואין ניאותין ממנו לפי שאינו מן המוכן -/
theorem not_prepared_nolad_shitta_split : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

end Daf_42b

namespace Daf_43a
open Talmud.Semantics.Shabbat

/-- [Shabbat 43a:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אין כלי ניטל אלא לדבר הניטל בשבת -/
theorem shabbat_43a_vessel_only_for_need : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.toProtectFromLoss = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true := by decide +kernel

/-- [Shabbat 43a:11] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל כופה עליה כלי בשביל שלא תשבר -/
theorem shabbat_43a_nolad_egg_for_its_space : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.noNeed = false := by decide +kernel

/-- [Shabbat 43a:12] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): באבנים מקורזלות דחזיין לבית הכסא -/
theorem shabbat_43a_stones_usable_not_muktzeh : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forItsSpace = false ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.notMuktzeh MovePurpose.forItsSpace = true := by decide +kernel

end Daf_43a

namespace Daf_43b
open Talmud.Semantics.Shabbat

/-- [Shabbat 43b:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא דבר שאין מתכוין — אסור -/
theorem davar_sheino_mitkaven_dispute : evaluateMelacha .rYehudah .davarSheinoMitkaven false = .rabbinicProhibition ∧ evaluateMelacha .rShimon .davarSheinoMitkaven false = .permitted := by decide +kernel

/-- [Shabbat 43b:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לית ליה מוקצה -/
theorem rShimon_no_muktzeh_nolad : canMoveMuktzeh .rYehudah .nolad .forPermittedUse = false ∧ canMoveMuktzeh .rShimon .nolad .forPermittedUse = true := by decide +kernel

/-- [Shabbat 43b:1] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא לא חשיב עלייהו מאי — אסור -/
theorem undesignated_muktzeh_forbidden : ∀ s : ShabbatShitta, canMoveMuktzeh s .machmatGufu .noNeed = false := by intro s; cases s <;> rfl

end Daf_43b

namespace Daf_44a
open Talmud.Semantics.Shabbat

/-- [Shabbat 44a:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי שמעון אומר: כל הנרות מטלטלין -/
theorem shabbat_44a_nolad_lamp_machloket : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 44a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דלית ליה מוקצה -/
theorem shabbat_44a_no_muktzeh_movable : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.notMuktzeh MovePurpose.noNeed = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.notMuktzeh MovePurpose.noNeed = true := by decide +kernel

/-- [Shabbat 44a:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מטה שיחדה למעות אסור לטלטלה -/
theorem shabbat_44a_bed_designated_for_money : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by decide +kernel

end Daf_44a

namespace Daf_44b
open Talmud.Semantics.Shabbat

/-- [Shabbat 44b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): הניח עליה מעות — אסור לטלטלה -/
theorem money_on_bed_muktzeh_forbidden : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; cases s <;> cases p <;> rfl

/-- [Shabbat 44b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): לא הניח עליה מעות — מותר לטלטלה -/
theorem bed_without_money_permitted : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.notMuktzeh p = true := by intro s p; cases s <;> cases p <;> rfl

/-- [Shabbat 44b:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ההיא רבי שמעון היא דלית ליה מוקצה -/
theorem yehudah_shimon_muktzeh_split : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

end Daf_44b

namespace Daf_45a
open Talmud.Semantics.Shabbat

/-- [Shabbat 45a:2] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כדי הוא רבי שמעון לסמוך עליו בשעת הדחק -/
theorem shimon_lenient_yehudah_strict_nolad : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false := by decide +kernel

/-- [Shabbat 45a:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ומה היכא דלא דחייה בידים אית ליה מוקצה -/
theorem yehudah_strict_nolad_any_purpose : ∀ p : MovePurpose, canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad p = false := by intro p; cases p <;> rfl

/-- [Shabbat 45a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין מוקצה לרבי שמעון אלא שמן שבנר בשעה שהוא דולק -/
theorem shimon_nolad_only_with_purpose : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true := by decide +kernel

end Daf_45a

namespace Daf_45b
open Talmud.Semantics.Shabbat

/-- [Shabbat 45b:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ורבי יהושע בן לוי אמר: הלכה כרבי שמעון -/
theorem nolad_yehudah_vs_shimon_permitted_use : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 45b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מאן דאית ליה מוקצה — אית ליה נולד -/
theorem yehudah_nolad_forbidden_all_purposes : ∀ p : MovePurpose, canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad p = false := by intro p; cases p <;> rfl

/-- [Shabbat 45b:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): בדאית ביה ביצה -/
theorem shimon_nolad_egg_only_when_needed : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.noNeed = false := by decide +kernel

end Daf_45b

namespace Daf_46a
open Talmud.Semantics.Shabbat

/-- [Shabbat 46a:7] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דנפטא נמי שרי לטלטולה -/
theorem naphtha_lamp_movable_for_permitted_use : canMoveMuktzeh .rYehudah .keliShemelachtoLeheter .forPermittedUse = true ∧ canMoveMuktzeh .rShimon .keliShemelachtoLeheter .forPermittedUse = true := by decide +kernel

/-- [Shabbat 46a:8] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כל צרורות שבחצר מטלטלין -/
theorem courtyard_stones_not_movable : canMoveMuktzeh .rYehudah .machmatGufu .forPermittedUse = false ∧ canMoveMuktzeh .rShimon .machmatGufu .forPermittedUse = false ∧ canMoveMuktzeh .rShimon .machmatGufu .noNeed = false := by decide +kernel

/-- [Shabbat 46a:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שרגא דמשחא שרי לטלטולה -/
theorem oil_lamp_movable_only_with_need : canMoveMuktzeh .rShimon .keliShemelachtoLeheter .forItsSpace = true ∧ canMoveMuktzeh .rShimon .keliShemelachtoLeheter .noNeed = false := by decide +kernel

end Daf_46a

namespace Daf_46b
open Talmud.Semantics.Shabbat

/-- [Shabbat 46b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דבר שאין מתכוין — מותר -/
theorem rshimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 46b:7] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): גורר אדם כסא מטה וספסל -/
theorem davar_sheino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 46b:8] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כי לא מיכוין שרי רבי שמעון לכתחילה -/
theorem rshimon_unintended_vs_secondary_purpose : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

end Daf_46b

namespace Daf_47a
open Talmud.Semantics.Shabbat

/-- [Shabbat 47a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הואיל דנעשה בסיס לדבר האסור -/
theorem base_for_prohibited_not_movable : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; cases s <;> cases p <;> decide +kernel

/-- [Shabbat 47a:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): המחזיר מטה של טרסיים בשבת -/
theorem returning_bed_standard_liable : ∀ (s : ShabbatShitta), evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> decide +kernel

/-- [Shabbat 47a:7] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): פטור, אבל אסור -/
theorem exempt_but_forbidden_differs_from_liable : (∀ (s : ShabbatShitta), evaluateMelacha s MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition) ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false := by exact ⟨fun s => by cases s <;> decide +kernel, by decide +kernel⟩

end Daf_47a

namespace Daf_48a
open Talmud.Semantics.Shabbat

/-- [Shabbat 48a:12] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): הפותח בית הצואר בשבת -/
theorem opening_neck_opening_liable_chatat : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Shabbat 48a:5] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): עומד ומפקיר קופה של מוכין -/
theorem abaye_stuffing_not_muktzeh : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.notMuktzeh p = true := by intro s p; rfl

/-- [Shabbat 48a:8] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חזי למזגא עלייהו -/
theorem usable_insulation_movable_for_use : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by decide +kernel

end Daf_48a

namespace Daf_49b
open Talmud.Semantics.Shabbat

/-- [Shabbat 49b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אבות מלאכות ארבעים חסר אחת -/
theorem avot_melachot_thirty_nine : allMelachot.length = 39 := by decide +kernel

/-- [Shabbat 49b:12] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ואתם לא תכניסו מרשות הרבים לרשות היחיד -/
theorem hachnasah_harabim_to_yachid_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 49b:13] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מרשות היחיד לרשות היחיד דרך רשות הרבים -/
theorem yachid_to_yachid_via_harabim : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 49b:2] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): נסרין של בעל הבית מטלטלין אותן, ושל אומן אין מטלטלין אותן -/
theorem nesarim_homeowner_vs_craftsman : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.notMuktzeh MovePurpose.noNeed = true ∧ canMoveMuktzeh s MuktzehCategory.machmatChesronKis MovePurpose.noNeed = false := by intro s; cases s <;> exact ⟨rfl, rfl⟩

end Daf_49b

namespace Daf_50a
open Talmud.Semantics.Shabbat

/-- [Shabbat 50a:18] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דבר שאין מתכוין — אסור -/
theorem rYehudah_davar_sheino_mitkaven_forbidden : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 50a:18] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דבר שאין מתכוין — מותר -/
theorem rShimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 50a:17] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): הא רבי יהודה, הא רבי שמעון -/
theorem yehudah_shimon_differ_on_davar_sheino_mitkaven : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

end Daf_50a

namespace Daf_50b
open Talmud.Semantics.Shabbat

/-- [Shabbat 50b:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): האי תנא אליבא דרבי יהודה סבר גריר -/
theorem yehudah_davar_sheino_mitkaven_rabbinic : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 50b:3] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): במאי אוקימתא -/
theorem shimon_davar_sheino_mitkaven_permitted : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 50b:2] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ותרי תנאי אליבא דרבי יהודה -/
theorem shittot_differ_only_on_unintended : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

end Daf_50b

namespace Daf_53a
open Talmud.Semantics.Shabbat

/-- [Shabbat 53a:14] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לרשות הרבים הוא דלא, הא בחצר — שפיר דמי -/
theorem courtyard_permitted_public_domain_prohibited : evaluateCarry .reshutHayachid .reshutHayachid false false false false = .permitted ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 53a:2] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דילמא נפלה ליה ואתי לאתויי -/
theorem fallen_cloth_carry_four_amot_public_liable : evaluateCarry .reshutHarabim .reshutHarabim true true false false = .torahLiable := by decide +kernel

/-- [Shabbat 53a:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אוכף שעל גבי חמור — לא יטלטלנו בידו -/
theorem saddle_no_need_not_movable : canMoveMuktzeh .rYehudah .keliShemelachtoLeheter .noNeed = false ∧ canMoveMuktzeh .rShimon .keliShemelachtoLeheter .noNeed = false := by decide +kernel

end Daf_53a

namespace Daf_57a
open Talmud.Semantics.Shabbat

/-- [Shabbat 57a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם יצאת אינה חייבת חטאת -/
theorem shabbat_57a_not_chatat_if_went_out : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 57a:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דילמא מיתרמי לה טבילה של מצוה ושריא להו, ואתי לאתויינהו ארבע אמות ברשות הרבים -/
theorem shabbat_57a_feared_carrying_four_amot_is_torah : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 57a:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא תצא אשה לא בחוטי צמר ולא בחוטי פשתן ולא ברצועות שבראשה -/
theorem shabbat_57a_decree_is_rabbinic_not_torah : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_57a

namespace Daf_58a
open Talmud.Semantics.Shabbat

/-- [Shabbat 58a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): היוצא בטלית מקפלת ומונחת לו על כתפיו בשבת -/
theorem folded_tallit_on_shoulders_chatat : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 58a:16] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דילמא מיפסיק ואתי לאיתויי -/
theorem decree_lest_it_fall_is_rabbinic_not_torah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_58a

namespace Daf_59b
open Talmud.Semantics.Shabbat

/-- [Shabbat 59b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא תצא אשה בעיר של זהב, ואם יצתה חייבת חטאת, דברי רבי מאיר -/
theorem meir_city_of_gold_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 59b:2] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): וחכמים אומרים: לא תצא, ואם יצתה — פטורה -/
theorem rabbanan_city_of_gold_forbidden_exempt : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 59b:3] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי מאיר סבר משוי הוא. ורבנן סברי תכשיט הוא -/
theorem meir_rabbanan_differ_but_neither_permits : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false ≠ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.permitted := by decide +kernel

end Daf_59b

namespace Daf_60a
open Talmud.Semantics.Shabbat

/-- [Shabbat 60a:7] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם יצא — אינו חייב חטאת -/
theorem shabbat_60a_wearing_out_no_chatat : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 60a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): יש עליה חותם — משוי -/
theorem shabbat_60a_burden_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_60a

namespace Daf_61a
open Talmud.Semantics.Shabbat

/-- [Shabbat 61a:12] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): דילמא אתי לאיתויי ברשות הרבים -/
theorem carry_private_to_public_complete_liable : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable := by decide +kernel

/-- [Shabbat 61a:13] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): ואם יצא אינו חייב חטאת -/
theorem carry_incomplete_not_chatat : evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false ≠ .torahLiable := by decide +kernel

end Daf_61a

namespace Daf_61b
open Talmud.Semantics.Shabbat

/-- [Shabbat 61b:9] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ואתי לאיתויינהו ארבע אמות ברשות הרבים -/
theorem amulet_four_amot_public_domain_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 61b:10] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בחולה שיש בו סכנה -/
theorem amulet_dangerous_patient_pikuach_nefesh : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true true false true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Shabbat 61b:10] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אחד חולה שיש בו סכנה ואחד חולה שאין בו סכנה -/
theorem amulet_danger_vs_nondanger_carry_differs : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true true false true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_61b

namespace Daf_62a
open Talmud.Semantics.Shabbat

/-- [Shabbat 62a:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חייבת חטאת, דברי רבי מאיר -/
theorem meir_kovelet_liable_vs_incomplete : evaluateCarry .reshutHayachid .reshutHarabim true true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim true false false false ≠ .torahLiable := by decide +kernel

/-- [Shabbat 62a:21] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דאמרי פטור אבל אסור -/
theorem rabbanan_patur_aval_assur_carry : evaluateCarry .reshutHayachid .reshutHarabim true false false false = .rabbinicProhibition ∧ evaluateCarry .reshutHarabim .reshutHayachid false false false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 62a:14] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והא הוצאה כלאחר יד היא -/
theorem kelachar_yad_not_torah_liable : evaluateMelacha .rShimon .shinui false = .rabbinicProhibition ∧ evaluateMelacha .rShimon .standardIntended false = .torahLiable := by decide +kernel

end Daf_62a

namespace Daf_63a
open Talmud.Semantics.Shabbat

/-- [Shabbat 63a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ואם יצא — חייב חטאת -/
theorem weapon_carry_out_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 63a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא יצא האיש לא בסייף ולא בקשת -/
theorem weapon_carry_not_permitted_and_incomplete_rabbinic : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false ≠ ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_63a

namespace Daf_65b
open Talmud.Semantics.Shabbat

/-- [Shabbat 65b:6] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): להוציא לבנה קטן בשבת -/
theorem carry_out_private_to_public_liable : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

/-- [Shabbat 65b:9] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אין דרך הוצאה בכך -/
theorem unusual_manner_carrying_only_rabbinic : evaluateMelacha .rShimon .shinui false = .rabbinicProhibition ∧ evaluateMelacha .rYehudah .shinui false = .rabbinicProhibition ∧ evaluateMelacha .rYehudah .standardIntended false = .torahLiable := by decide +kernel

end Daf_65b

namespace Daf_69a
open Talmud.Semantics.Shabbat

/-- [Shabbat 69a:5] (mishnah, kernel=Shabbat, app_votes=2/3, stmt_votes=2/3): אבות מלאכות ארבעים חסר אחת -/
theorem avot_melachot_thirty_nine : allMelachot.length = 39 := by decide +kernel

/-- [Shabbat 69a:5] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חייב על כל אחת ואחת -/
theorem avot_melachot_distinct_each_counted : allMelachot.Nodup ∧ (∀ m : Melacha, m ∈ allMelachot) := by refine ⟨by decide +kernel, ?_⟩; intro m; cases m <;> decide +kernel

/-- [Shabbat 69a:5] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חייב על כל אחת ואחת -/
theorem standard_melacha_torah_liable_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_69a

namespace Daf_73a
open Talmud.Semantics.Shabbat

/-- [Shabbat 73a:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבות מלאכות ארבעים חסר אחת -/
theorem avot_melachot_thirty_nine_with_hotzaah : allMelachot.length = 39 ∧ Melacha.hotzaah ∈ allMelachot := by decide +kernel

/-- [Shabbat 73a:2] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כסבור רשות היחיד, ונמצאת רשות הרבים -/
theorem private_found_public_carry_liability : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 73a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דנתכוון לחתוך את התלוש וחתך את המחובר פטור -/
theorem unintended_cut_not_torah_liable : evaluateMelacha .rYehudah .davarSheinoMitkaven false ≠ .torahLiable ∧ evaluateMelacha .rShimon .davarSheinoMitkaven false ≠ .torahLiable := by decide +kernel

end Daf_73a

namespace Daf_73b
open Talmud.Semantics.Shabbat

/-- [Shabbat 73b:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דאמר מלאכה שאינה צריכה לגופה חייב עליה -/
theorem yehudah_vs_shimon_einah_tzrichah_legufah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 73b:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הני מילי מתקן -/
theorem mekalkel_exempt_even_rYehudah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false := by decide +kernel

/-- [Shabbat 73b:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): החופר גומא בשבת ואינו צריך אלא לעפרה — פטור עליה -/
theorem digging_for_dirt_not_torah_liable_either_shitta : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.mekalkel false ≠ ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false ≠ ShabbatVerdict.torahLiable := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.Shabbat

/-- [Shabbat 74a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): בקנון ובתמחוי לא יברור, ואם בירר — פטור אבל אסור -/
theorem borer_kanon_tamchui_patur_aval_assur : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 74a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ובנפה ובכברה לא יברור, ואם בירר — חייב חטאת -/
theorem borer_nafa_kevara_chayav_chatat : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 74a:5] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא קשיא: הא בקנון ותמחוי, הא בנפה וכברה -/
theorem borer_patur_vs_chayav_resolved_by_tool : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.Shabbat

/-- [Shabbat 74b:8] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הקושר והמתיר -/
theorem kosher_matir_distinct_melachot : Melacha.kosher ∈ allMelachot ∧ Melacha.matir ∈ allMelachot ∧ Melacha.kosher ≠ Melacha.matir := by decide +kernel

/-- [Shabbat 74b:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חייב שלש חטאות: אחת משום גוזז, ואחת משום מנפץ, ואחת משום טווה -/
theorem spinning_on_animal_three_distinct_avot : ([Melacha.gozez, Melacha.menapetz, Melacha.toveh] : List Melacha).Nodup ∧ ∀ m ∈ ([Melacha.gozez, Melacha.menapetz, Melacha.toveh] : List Melacha), m ∈ allMelachot := by decide +kernel

/-- [Shabbat 74b:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין דרך גזיזה בכך, ואין דרך מנפץ בכך, ואין דרך טוויה בכך -/
theorem unusual_manner_not_torah_liable : (∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition) ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false := by exact ⟨fun s => by cases s <;> rfl, by decide +kernel⟩

end Daf_74b

namespace Daf_75a
open Talmud.Semantics.Shabbat

/-- [Shabbat 75a:6] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מודה רבי שמעון -/
theorem rshimon_concedes_pesik_reisha : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 75a:6] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שאני הכא, דכמה דאית ביה נשמה טפי ניחא ליה -/
theorem pesik_reisha_desired_vs_undesired : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha s MelachaIntent.pesikReishaDeloNichaLei false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> decide

/-- [Shabbat 75a:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הצד חלזון והפוצעו -/
theorem trapping_snail_intended_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_75a

namespace Daf_75b
open Talmud.Semantics.Shabbat

/-- [Shabbat 75b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לאפוקי מדרבי יהודה, דתניא -/
theorem avot_melachot_count_chasar_achat : allMelachot.length = 39 ∧ allMelachot.length + 1 = 40 ∧ allMelachot.Nodup := by decide +kernel

/-- [Shabbat 75b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חייב משום מכה בפטיש -/
theorem mochek_mechatech_makeh_bepatish_are_avot : Melacha.mochek ∈ allMelachot ∧ Melacha.mechatech ∈ allMelachot ∧ Melacha.makehBepatish ∈ allMelachot := by decide +kernel

/-- [Shabbat 75b:7] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והוציאו בשבת — חייב חטאת עליו -/
theorem hotzaah_complete_liable_incomplete_rabbinic : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim false false false false = .rabbinicProhibition ∧ Melacha.hotzaah ∈ allMelachot := by decide +kernel

end Daf_75b

namespace Daf_80a
open Talmud.Semantics.Shabbat

/-- [Shabbat 80a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הוציא שתי אותיות וכתבן כשהוא מהלך — חייב -/
theorem rava_two_letters_carry_out_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 80a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל כרמלית — לא -/
theorem rabbah_karmelit_not_chatat : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 80a:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אביי אמר: אפילו כרמלית. אבל פיסלא — לא. -/
theorem abaye_karmelit_forbidden_pisla_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false ≠ ShabbatVerdict.permitted := by decide +kernel

end Daf_80a

namespace Daf_81b
open Talmud.Semantics.Shabbat

/-- [Shabbat 81b:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שאין מתכוין הוא -/
theorem shabbat_81b_davar_sheino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 81b:5] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אלמא דבר שאין מתכוין — אסור -/
theorem shabbat_81b_davar_sheino_mitkaven_forbidden_rYehudah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 81b:3] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם אמרו לצורך, יאמרו שלא לצורך -/
theorem shabbat_81b_need_versus_no_need : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false := by decide +kernel

end Daf_81b

namespace Daf_82b
open Talmud.Semantics.TempleAndPurity

/-- [Shabbat 82b:1] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): אבניו ועציו ועפריו מטמאים כשרץ -/
theorem shabbat_82b_idol_like_sheretz_av : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.terumahFood = TumahLevel.rishon := by decide +kernel

/-- [Shabbat 82b:1] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): רבי עקיבא אומר כנדה -/
theorem shabbat_82b_idol_like_niddah_same_transmission : [PurityTarget.personOrVessel, PurityTarget.chullinFood, PurityTarget.terumahFood, PurityTarget.kodeshFood].all (fun t => transmitTumah TumahLevel.av t == TumahLevel.rishon) = true := by decide +kernel

end Daf_82b

namespace Daf_83a
open Talmud.Semantics.TempleAndPurity

/-- [Shabbat 83a:2] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): עבודה זרה כשרץ ומשמשיה כשרץ -/
theorem idol_as_sheretz_person_vessel_chain : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Shabbat 83a:2] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): רבי עקיבא אומר: עבודה זרה כנדה ומשמשיה כשרץ -/
theorem akiva_idol_as_niddah_av_food_chain : transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah (transmitTumah TumahLevel.av PurityTarget.chullinFood) PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

end Daf_83a

namespace Daf_91b
open Talmud.Semantics.Shabbat

/-- [Shabbat 91b:4] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): הא קא מפיק מרשות היחיד לרשות הרבים -/
theorem carry_private_to_public_complete_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 91b:5] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אלא אסקופה כרמלית -/
theorem carry_private_to_karmelit_threshold_not_torah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 91b:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מפני שלא עשה מלאכתו בבת אחת -/
theorem carry_incomplete_act_exempt_from_torah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false := by decide +kernel

end Daf_91b

namespace Daf_92a
open Talmud.Semantics.Shabbat

/-- [Shabbat 92a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בתוך חיקו או על כתיפיו — חייב -/
theorem shabbat_92a_normal_carry_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 92a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כלאחר ידו, ברגלו, בפיו ובמרפקו -/
theorem shabbat_92a_unusual_manner_not_torah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 92a:4] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שניהן פטורין -/
theorem shabbat_92a_incomplete_akirah_exempt : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_92a

namespace Daf_92b
open Talmud.Semantics.Shabbat

/-- [Shabbat 92b:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המוציא ככר לרשות הרבים — חייב -/
theorem carry_loaf_private_to_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 92b:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הוציאוהו שנים — פטורין -/
theorem two_carry_loaf_not_torah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 92b:12] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): העושה את כולה ולא העושה את מקצתה -/
theorem whole_act_liable_joint_act_not : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha s MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> exact ⟨rfl, rfl⟩

end Daf_92b

namespace Daf_93a
open Talmud.Semantics.Shabbat

/-- [Shabbat 93a:1] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): יחיד שעשאה חייב, שנים שעשאוה — פטורין -/
theorem shimon_two_people_exempt_from_chatat : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 93a:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): יחיד שעשאה חייב -/
theorem shimon_single_person_liable_but_two_not : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shenayimSheasuha false := by decide +kernel

/-- [Shabbat 93a:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם לאו — פטורין -/
theorem yehudah_two_when_one_can_do_alone_exempt : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shenayimSheasuha false ≠ ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 93a:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): והוציאוהו לרשות הרבים -/
theorem carry_private_to_public_complete_is_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_93a

namespace Daf_93b
open Talmud.Semantics.Shabbat

/-- [Shabbat 93b:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): שנים שהוציאו קנה של גרדי — חייבין -/
theorem gerdi_reed_carry_out_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 93b:7] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): את המת במטה — חייב -/
theorem carry_out_liable_only_with_complete_akirah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 93b:8] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): המוציא אוכלין כשיעור, אם בכלי — חייב על האוכלין -/
theorem carry_in_from_public_liable_but_pikuach_nefesh_overrides : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_93b

namespace Daf_95a
open Talmud.Semantics.Shabbat

/-- [Shabbat 95a:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והאידנא דסבירא לן כרבי שמעון, שרי אפילו לכתחלה -/
theorem shabbat_95a_rabbi_shimon_permits_unintended : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 95a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כוחלת — משום צובעת, גודלת ופוקסת — משום בונה -/
theorem shabbat_95a_kocheles_tzovea_gudeles_boneh : Melacha.tzovea ∈ allMelachot ∧ Melacha.boneh ∈ allMelachot ∧ Melacha.tzovea ≠ Melacha.boneh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 95a:3] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מחבץ חייב — משום בורר, מגבן חייב — משום בונה -/
theorem shabbat_95a_machbetz_borer_megaben_boneh : Melacha.borer ∈ allMelachot ∧ Melacha.boneh ∈ allMelachot ∧ Melacha.borer ≠ Melacha.boneh ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_95a

namespace Daf_96a
open Talmud.Semantics.Shabbat

/-- [Shabbat 96a:4] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הזורק מרשות היחיד לרשות הרבים -/
theorem shabbat_96a_throw_between_private_and_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 96a:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי עקיבא מחייב, וחכמים פוטרין -/
theorem shabbat_96a_sages_exempt_private_to_private_via_public : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 96a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שתי גזוזטראות זו כנגד זו ברשות הרבים -/
theorem shabbat_96a_short_transfer_within_public_exempt : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_96a

namespace Daf_96b
open Talmud.Semantics.Shabbat

/-- [Shabbat 96b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא תפיקו ותיתו מרשות היחיד דידכו לרשות הרבים -/
theorem hotzaah_yachid_to_harabim_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 96b:4] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מה לי אפוקי ומה לי עיולי -/
theorem hachnasah_same_as_hotzaah : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false := by decide +kernel

/-- [Shabbat 96b:9] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): זרק ארבע אמות ברשות הרבים -/
theorem four_amot_in_harabim_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 96b:12] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והא במקום פטור קאזלא -/
theorem makom_patur_carry_permitted : evaluateCarry ShabbatDomain.makomPatur ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.permitted := by decide +kernel

end Daf_96b

namespace Daf_97a
open Talmud.Semantics.Shabbat

/-- [Shabbat 97a:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): המוציא משוי למעלה מעשרה -/
theorem carry_private_to_public_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 97a:15] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם היו רשויות שלו — מותר -/
theorem private_to_private_always_permitted : ∀ a b c : Bool, evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid a b c false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 97a:20] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אחת משום הוצאה, ואחת משום הכנסה -/
theorem rabbi_two_liabilities_hotzaah_hachnasah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_97a

namespace Daf_97b
open Talmud.Semantics.Shabbat

/-- [Shabbat 97b:4] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מרשות היחיד לרשות הרבים ועבר ארבע אמות ברשות הרבים -/
theorem shabbat_97b_yachid_to_rabbim_carry_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 97b:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא אפיק לה מרשות היחיד לרשות הרבים -/
theorem shabbat_97b_hotzaah_requires_complete_hanachah : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 97b:13] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק מרשות הרבים לרשות הרבים ורשות היחיד באמצע -/
theorem shabbat_97b_rabbim_four_amot_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_97b

namespace Daf_98a
open Talmud.Semantics.Shabbat

/-- [Shabbat 98a:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): פחות מארבע אמות — פטור -/
theorem less_than_four_amot_exempt : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 98a:2] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): עגלות, תחתיהן וביניהן וצדיהן רשות הרבים -/
theorem wagons_public_domain_four_amot_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false ≠ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false := by decide +kernel

end Daf_98a

namespace Daf_99a
open Talmud.Semantics.Shabbat

/-- [Shabbat 99a:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הנוטל מהן והנותן על גבן -/
theorem pit_rim_ten_by_four_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 99a:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): פחות מכן -/
theorem pit_rim_smaller_exempt : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 99a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): תחתיהן וביניהן וצידיהן רשות הרבים -/
theorem carts_public_domain_four_amot_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_99a

namespace Daf_99b
open Talmud.Semantics.Shabbat

/-- [Shabbat 99b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): וזרק ונח על גביו — חייב -/
theorem throw_onto_wall_made_reshut_hayachid_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 99b:6] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כיון דאינו רחב ארבע — מקום פטור הוא -/
theorem throw_onto_narrow_wall_makom_patur_permitted : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 99b:9] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): והזורק בארץ ארבע אמות — חייב -/
theorem throw_four_amot_in_public_domain_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_99b

namespace Daf_100a
open Talmud.Semantics.Shabbat

/-- [Shabbat 100a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מים לא מבטלי מחיצתא, פירות מבטלי מחיצתא -/
theorem pit_water_vs_fruit_carry : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.makomPatur false true false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 100a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הזורק בארץ ארבע אמות — חייב -/
theorem throw_four_amot_ground_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 100a:9] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): זרק לתוך ארבע אמות ונתגלגל חוץ לארבע אמות — פטור -/
theorem throw_within_four_amot_exempt_vs_beyond_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_100a

namespace Daf_100b
open Talmud.Semantics.Shabbat

/-- [Shabbat 100b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק בים ארבע אמות — פטור -/
theorem throw_in_sea_four_amot_not_torah_liable : evaluateCarry .karmelit .karmelit true true false false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 100b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק לתוכו ארבע אמות — חייב -/
theorem throw_in_shallow_public_four_amot_liable : evaluateCarry .reshutHarabim .reshutHarabim true true false false = .torahLiable := by decide +kernel

/-- [Shabbat 100b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הזורק מן הים ליבשה, ומן היבשה לים -/
theorem throw_sea_to_land_not_torah_liable : evaluateCarry .karmelit .reshutHayachid true true false false ≠ .torahLiable := by decide +kernel

/-- [Shabbat 100b:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): קא מטלטל מכרמלית לרשות היחיד -/
theorem ship_carry_karmelit_to_private_without_place_prohibited : evaluateCarry .karmelit .reshutHayachid false true false false = .rabbinicProhibition := by decide +kernel

end Daf_100b

namespace Daf_101a
open Talmud.Semantics.Shabbat

/-- [Shabbat 101a:1] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דקא מטלטלין מכרמלית לרשות היחיד -/
theorem karmelit_to_yachid_rabbinic : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 101a:1] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): נמי קמטלטל מרשות היחיד לכרמלית -/
theorem yachid_to_karmelit_same_as_reverse : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = evaluateCarry ShabbatDomain.karmelit ShabbatDomain.reshutHayachid false true false false := by decide +kernel

/-- [Shabbat 101a:3] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): נעץ קנה ברשות הרבים ובראשו טרסקל, וזרק ונח על גביו — חייב -/
theorem throw_rabbim_to_yachid_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_101a

namespace Daf_101b
open Talmud.Semantics.Shabbat

/-- [Shabbat 101b:3] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מערבין ומטלטלין מזו לזו -/
theorem tied_ships_eruv_permits_carrying : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false true false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 101b:3] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): נפסקו — נאסרו -/
theorem severed_ships_carrying_prohibited : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 101b:3] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חזרו להיתרן הראשון -/
theorem restored_ships_return_to_permission : ∀ a b : Bool, evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit a b true false = ShabbatVerdict.permitted := by decide +kernel

end Daf_101b

namespace Daf_102a
open Talmud.Semantics.Shabbat

/-- [Shabbat 102a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא נחה — חייב -/
theorem throw_rests_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 102a:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): קלטה אחר או קלטה כלב או שנשרפה -/
theorem throw_caught_not_torah_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 102a:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אף אם היתה שבת -/
theorem hotzaah_complete_vs_incomplete : ∀ f t : ShabbatDomain, (f = ShabbatDomain.reshutHayachid ∧ t = ShabbatDomain.reshutHarabim) → (evaluateCarry f t false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry f t false false false false = ShabbatVerdict.rabbinicProhibition) := by intro f t h; obtain ⟨rfl, rfl⟩ := h; decide +kernel

end Daf_102a

namespace Daf_102b
open Talmud.Semantics.Shabbat

/-- [Shabbat 102b:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): זה הכלל: כל העושה מלאכה, ומלאכתו מתקיימת בשבת — חייב -/
theorem durable_melacha_standard_liable : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> rfl

/-- [Shabbat 102b:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רב אמר: משום בונה, ושמואל אמר: משום מכה בפטיש -/
theorem rav_shmuel_boneh_vs_makeh_bepatish : Melacha.boneh ∈ allMelachot ∧ Melacha.makehBepatish ∈ allMelachot ∧ Melacha.boneh ≠ Melacha.makehBepatish := by decide +kernel

end Daf_102b

namespace Daf_103a
open Talmud.Semantics.Shabbat

/-- [Shabbat 103a:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מודה רבי שמעון, ב״פסיק רישיה ולא ימות״ -/
theorem pesik_reisha_liable_both_shittot : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 103a:7] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): וכגון דלא קמיכוין -/
theorem unintended_permitted_but_pesik_reisha_liable_rShimon : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 103a:7] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא צריכא, דקעביד בארעא דחבריה -/
theorem pesik_reisha_undesired_rabbinic_both_shittot : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReishaDeloNichaLei false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReishaDeloNichaLei false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_103a

namespace Daf_104b
open Talmud.Semantics.Shabbat

/-- [Shabbat 104b:1] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): הכותב שתי אותיות בהעלם אחד — חייב -/
theorem kotev_two_letters_standard_liable : Melacha.kotev ∈ allMelachot ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 104b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לאחר ידו ברגלו בפיו ובמרפקו -/
theorem kotev_shinui_exempt_but_rabbinic : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

/-- [Shabbat 104b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): נתכוון לכתוב חי״ת וכתב שתי זיינין -/
theorem kotev_unintended_result_not_torah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false ≠ ShabbatVerdict.torahLiable := by decide +kernel

end Daf_104b

namespace Daf_105b
open Talmud.Semantics.Shabbat

/-- [Shabbat 105b:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): הקורע בחמתו ועל מתו, וכל המקלקלין — פטורין -/
theorem mekalkel_not_torah_liable_both_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.mekalkel false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> rfl

/-- [Shabbat 105b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא רבי יהודה, דאמר מלאכה שאין צריכה לגופה — חייב עליה -/
theorem rYehudah_einah_tzrichah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 105b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא רבי שמעון, דאמר מלאכה שאין צריכה לגופה — פטור עליה -/
theorem rShimon_einah_tzrichah_exempt : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 105b:7] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הא — רבי יהודה, הא — רבי שמעון -/
theorem einah_tzrichah_machloket_differs : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false := by decide +kernel

end Daf_105b

namespace Daf_106a
open Talmud.Semantics.Shabbat

/-- [Shabbat 106a:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): וכל המקלקלין פטורין -/
theorem mekalkel_not_torah_liable : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.mekalkel false ≠ ShabbatVerdict.torahLiable := by intro s; cases s <;> decide

/-- [Shabbat 106a:2] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חובל בצריך לכלבו, מבעיר בצריך לאפרו -/
theorem constructive_need_differs_from_mekalkel : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.mekalkel false ≠ ShabbatVerdict.torahLiable := by decide

/-- [Shabbat 106a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מתקן הוא, כדרב אשי -/
theorem mesaken_is_torah_liable : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> decide

end Daf_106a

namespace Daf_106b
open Talmud.Semantics.Shabbat

/-- [Shabbat 106b:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): צבי שנכנס לבית ונעל אחד בפניו -/
theorem one_locker_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 106b:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): נעלו שנים — פטורין -/
theorem two_lockers_not_torah_liable : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> decide

/-- [Shabbat 106b:10] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא יכול אחד לנעול ונעלו שנים -/
theorem one_vs_two_distinction : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false ≠ evaluateMelacha s MelachaIntent.shenayimSheasuha false := by intro s; cases s <;> decide

end Daf_106b

namespace Daf_107a
open Talmud.Semantics.Shabbat

/-- [Shabbat 107a:3] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): כל פטורי דשבת פטור אבל אסור -/
theorem shmuel_general_patur_aval_assur : evaluateMelacha .rShimon .einahTzrichahLegufah false = .rabbinicProhibition ∧ evaluateMelacha .rShimon .mekalkel false = .rabbinicProhibition ∧ evaluateMelacha .rShimon .shinui false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 107a:1] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): לא, פטור ומותר -/
theorem patur_umutar_unintended_deer : evaluateMelacha .rShimon .davarSheinoMitkaven false = .permitted ∧ evaluateMelacha .rYehudah .davarSheinoMitkaven false = .rabbinicProhibition := by decide +kernel

/-- [Shabbat 107a:3] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): לבר מהני תלת דפטור ומותר -/
theorem patur_umutar_exception_differs : evaluateMelacha .rShimon .davarSheinoMitkaven false ≠ evaluateMelacha .rShimon .shinui false := by decide +kernel

end Daf_107a

namespace Daf_107b
open Talmud.Semantics.Shabbat

/-- [Shabbat 107b:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי שמעון היא, דאמר מלאכה שאין צריכה לגופה — פטור עליה -/
theorem rShimon_einah_tzrichah_legufah_not_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false ≠ ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 107b:9] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם לעשות לה פה — חייב, אם להוציא ממנה לחה — פטור -/
theorem einah_tzrichah_legufah_yehudah_vs_shimon : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 107b:9] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם לעשות לה פה — חייב -/
theorem standard_intended_liable_all_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> decide

end Daf_107b

namespace Daf_111b
open Talmud.Semantics.Shabbat

/-- [Shabbat 111b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מודה רבי שמעון ב״פסיק רישיה ולא ימות״ -/
theorem shimon_concedes_pesik_reisha : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 111b:2] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רב אמר: הלכה כרבי יהודה, ושמואל אמר: הלכה כרבי שמעון -/
theorem rav_shmuel_shittot_differ_on_unintended : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Shabbat 111b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): אף על גב דלא שכיח, שרי -/
theorem shimon_permits_unintended_yehudah_forbids : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_111b

namespace Daf_112a
open Talmud.Semantics.Shabbat

/-- [Shabbat 112a:1] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חיובא הוא דליכא, הא איסורא — איכא -/
theorem knot_no_liability_but_forbidden : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 112a:4] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): חייב חטאת, ותניא אידך: פטור אבל אסור, ותניא אידך: מותר לכתחילה -/
theorem three_beraita_verdicts_distinct : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ ShabbatVerdict.torahLiable ≠ ShabbatVerdict.rabbinicProhibition ∧ ShabbatVerdict.rabbinicProhibition ≠ ShabbatVerdict.permitted ∧ ShabbatVerdict.torahLiable ≠ ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 112a:7] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): השתא פטור אבל אסור קא קשיא לי -/
theorem exempt_but_forbidden_differs_from_chatat : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

end Daf_112a

namespace Daf_117a
open Talmud.Semantics.Shabbat

/-- [Shabbat 117a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מודה רבי שמעון -/
theorem rShimon_concedes_pesik_reisha : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Shabbat 117a:1] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואף על פי שיש בתוכו מעות -/
theorem money_bag_muktzeh_contrast : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.toProtectFromLoss = false ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 117a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הכשר מבוי -/
theorem mavoi_eruv_carry_karmelit : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_117a

namespace Daf_120a
open Talmud.Semantics.Shabbat

/-- [Shabbat 120a:3] (mishnah, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): להיכן מצילין אותן — לחצר המעורבת -/
theorem shabbat_120a_rescue_to_eruv_courtyard_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid false false true false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 120a:3] (machloket, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): אף לשאינה מעורבת -/
theorem shabbat_120a_ben_beteira_non_eruv_courtyard : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true false false ≠ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.karmelit false true true false := by decide +kernel

end Daf_120a

namespace Daf_120b
open Talmud.Semantics.Shabbat

/-- [Shabbat 120b:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מודה רבי שמעון ב״פסיק רישיה ולא ימות״ -/
theorem rShimon_concedes_pesik_reisha : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 120b:4] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): משום דרב סבר לה כרבי יהודה -/
theorem pesik_reisha_same_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false := by decide +kernel

/-- [Shabbat 120b:6] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מר סבר גזרינן, ומר סבר לא גזרינן -/
theorem door_fire_davar_sheeino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

end Daf_120b

namespace Daf_121b
open Talmud.Semantics.Shabbat

/-- [Shabbat 121b:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מלאכה שאינה צריכה לגופה חייב עליה -/
theorem yehudah_einah_tzrichah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 121b:4] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אלא לאו רבי שמעון -/
theorem shimon_einah_tzrichah_rabbinic_only : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 121b:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אילימא רבי יהודה -/
theorem yehudah_shimon_differ_einah_tzrichah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false := by decide +kernel

end Daf_121b

namespace Daf_122b
open Talmud.Semantics.Shabbat

/-- [Shabbat 122b:5] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): נוטל אדם קורנס — לפצע בו את האגוזין -/
theorem hammer_for_permitted_use_movable : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 122b:16] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דבר שמלאכתו לאיסור, אפילו לצורך גופו — אסור -/
theorem prohibited_utensil_needs_purpose : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by decide +kernel

/-- [Shabbat 122b:17] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רחת ומלגז מי מייחדי ליה לקטן -/
theorem rahat_malgez_permitted_utensil : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false := by decide +kernel

end Daf_122b

namespace Daf_123a
open Talmud.Semantics.Shabbat

/-- [Shabbat 123a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שמלאכתו לאיסור לצורך גופו -/
theorem leissur_for_body_or_space_permitted : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true := by decide +kernel

/-- [Shabbat 123a:2] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם יש בה שום — מטלטלין אותה -/
theorem mortar_with_garlic_movable_without_need_not : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false := by decide +kernel

/-- [Shabbat 123a:4] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ושוין שאם קצב עליו בשר שאסור לטלטלו -/
theorem leissur_utensil_no_need_forbidden : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.toProtectFromLoss = false := by decide +kernel

end Daf_123a

namespace Daf_123b
open Talmud.Semantics.Shabbat

/-- [Shabbat 123b:10] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): התירו דבר שמלאכתו להיתר לצורך גופו, וחזרו והתירו דבר שמלאכתו להיתר לצורך מקומו -/
theorem leheter_utensil_for_body_and_space : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.forItsSpace = true := by intro s; cases s <;> decide

/-- [Shabbat 123b:11] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דבר שמלאכתו לאיסור, לצורך גופו ולצורך מקומו — אין, מחמה לצל — לא -/
theorem issur_utensil_body_space_yes_loss_no : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.toProtectFromLoss = false := by intro s; cases s <;> decide

/-- [Shabbat 123b:12] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מדוכה, אם יש בה שום — מטלטלין אותה, ואם לאו — אין מטלטלין אותה -/
theorem mortar_garlic_use_vs_no_need : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false := by intro s; cases s <;> decide

end Daf_123b

namespace Daf_124a
open Talmud.Semantics.Shabbat

/-- [Shabbat 124a:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דבר שמלאכתו להיתר, בין לצורך גופו בין לצורך מקומו -/
theorem rava_leheter_gufo_and_mekomo : ∀ s : ShabbatShitta, canMoveMuktzeh s .keliShemelachtoLeheter .forPermittedUse = true ∧ canMoveMuktzeh s .keliShemelachtoLeheter .forItsSpace = true := by intro s; cases s <;> decide

/-- [Shabbat 124a:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ודבר שמלאכתו לאיסור, לצורך גופו ולצורך מקומו — אין -/
theorem rava_leissur_gufo_and_mekomo : ∀ s : ShabbatShitta, canMoveMuktzeh s .keliShemelachtoLeissur .forPermittedUse = true ∧ canMoveMuktzeh s .keliShemelachtoLeissur .forItsSpace = true := by intro s; cases s <;> decide

/-- [Shabbat 124a:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מחמה לצל — לא -/
theorem rava_leissur_not_for_chama_letzel : ∀ s : ShabbatShitta, canMoveMuktzeh s .keliShemelachtoLeissur .toProtectFromLoss = false ∧ canMoveMuktzeh s .keliShemelachtoLeissur .noNeed = false := by intro s; cases s <;> decide

end Daf_124a

namespace Daf_124b
open Talmud.Semantics.Shabbat

/-- [Shabbat 124b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל לצורך גופו ולצורך מקומו — מותר -/
theorem rav_need_of_object_or_place_permitted : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.toProtectFromLoss = false := by decide +kernel

/-- [Shabbat 124b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): זהו טלטול שלא לצורך, ואסור -/
theorem moving_without_need_forbidden_for_prohibited_use_utensil : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false := by intro s; cases s <;> rfl

/-- [Shabbat 124b:16] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דמר סבר מוכן הוא, ומר סבר נולד הוא -/
theorem broken_on_shabbat_nolad_dispute : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

end Daf_124b

namespace Daf_125a
open Talmud.Semantics.Shabbat

/-- [Shabbat 125a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הני נמי חזיין לכסויי בהו טינופא -/
theorem mat_shreds_movable_since_usable : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 125a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): שירי פרוזמיות — אסור לטלטלן בשבת -/
theorem useless_scraps_not_movable : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by decide +kernel

/-- [Shabbat 125a:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי יהודה אומר: אין ניטלין -/
theorem old_oven_shards_dispute : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.forItsSpace = false := by decide +kernel

end Daf_125a

namespace Daf_126b
open Talmud.Semantics.Shabbat

/-- [Shabbat 126b:17] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רבי יהודה היא, דאית ליה מוקצה -/
theorem yehudah_muktzeh_stricter_than_shimon : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 126b:14] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אם התקינן למאכל בהמה — מטלטלין אותן -/
theorem prepared_bundles_movable_unprepared_not : (canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.notMuktzeh MovePurpose.noNeed = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.notMuktzeh MovePurpose.noNeed = true) ∧ (canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.noNeed = false) := by decide +kernel

/-- [Shabbat 126b:6] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): בין כך ובין כך ניטלין בשבת -/
theorem vessel_covers_movable_for_use : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true := by decide +kernel

end Daf_126b

namespace Daf_127a
open Talmud.Semantics.Shabbat

/-- [Shabbat 127a:1] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ומני — רבי שמעון היא, דלית ליה מוקצה -/
theorem shimon_yehudah_nolad_dispute : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false := by decide +kernel

/-- [Shabbat 127a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דלית ליה מוקצה -/
theorem shimon_at_least_as_lenient_muktzeh : ∀ (c : MuktzehCategory) (p : MovePurpose), canMoveMuktzeh ShabbatShitta.rYehudah c p = true → canMoveMuktzeh ShabbatShitta.rShimon c p = true := by intro c p; cases c <;> cases p <;> decide

end Daf_127a

namespace Daf_128a
open Talmud.Semantics.Shabbat

/-- [Shabbat 128a:17] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ורב כרבי יהודה סבירא ליה דאית ליה מוקצה -/
theorem rav_yehudah_vs_shimon_nolad : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 128a:11] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם לאו — אין מטלטלין אותן -/
theorem unprepared_bundles_not_movable : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; rfl

/-- [Shabbat 128a:18] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): במוקצה לטלטל — סבר לה כרבי שמעון -/
theorem rav_hunah_lenient_on_moving : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.noNeed = false := by decide +kernel

end Daf_128a

namespace Daf_128b
open Talmud.Semantics.Shabbat

/-- [Shabbat 128b:23] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מחללין עליה את השבת -/
theorem yoledet_pikuach_nefesh_overrides_all : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; cases s <;> cases i <;> rfl

/-- [Shabbat 128b:13] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ומחללין עליה את השבת -/
theorem yoledet_shabbat_desecration_contrast : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Shabbat 128b:22] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): דכמה דאפשר לשנויי -/
theorem rav_ashi_shinui_reduces_to_rabbinic : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_128b

namespace Daf_129a
open Talmud.Semantics.Shabbat

/-- [Shabbat 129a:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): בין אמרה ״צריכה אני״, ובין אמרה ״אין צריכה אני״ — מחללין עליה את השבת -/
theorem open_grave_overrides_all_intents : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

/-- [Shabbat 129a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הלכה כמר זוטרא, ספק נפשות להקל -/
theorem safek_nefashot_lenient_contrast : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Shabbat 129a:6] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אין מחללין עליה את השבת, אבל עושין על ידי ארמאי -/
theorem no_danger_not_pikuach_nefesh : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false ≠ ShabbatVerdict.requiredPikuachNefesh := by intro s; cases s <;> decide

end Daf_129a

namespace Daf_130a
open Talmud.Semantics.Deontic

/-- [Shabbat 130a:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): כל מלאכה שאפשר לעשותה מערב שבת — אינה דוחה את השבת -/
theorem akiva_doable_before_shabbat_never_overrides : ∀ s : Severity, asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := s } = false := by intro s; cases s <;> rfl

/-- [Shabbat 130a:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ומילה שאי אפשר לעשותה מערב שבת דוחה את השבת -/
theorem akiva_milah_cannot_be_done_before_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_130a

namespace Daf_130b
open Talmud.Semantics.Shabbat

/-- [Shabbat 130b:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבי שמעון אומר: אחד גגות ואחד קרפיפות ואחד חצירות -/
theorem shimon_single_domain_carry_permitted : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHayachid true false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 130b:2] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כשם שאין מביאין אותו דרך רשות הרבים -/
theorem public_domain_route_prohibited : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 130b:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מבוי שלא נשתתפו בו — אין מטלטלין בו אלא בארבע אמות -/
theorem unshared_alley_four_amot_limit : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 130b:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא עירבו חצירות עם בתים — מותר לטלטל בכולו -/
theorem eruv_permits_full_alley_carry : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false true false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false ≠ ShabbatVerdict.permitted := by decide +kernel

end Daf_130b

namespace Daf_132a
open Talmud.Semantics.Deontic

/-- [Shabbat 132a:22] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): מחלליה מות יומת -/
theorem shabbat_milah_general_aseh_fails_capital : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahCapital } = false := by decide +kernel

/-- [Shabbat 132a:22] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): תלמוד לומר: ״ביום״ -/
theorem shabbat_milah_needs_special_verse_vs_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahCapital } = false := by decide +kernel

end Daf_132a

namespace Daf_132b
open Talmud.Semantics.Deontic

/-- [Shabbat 132b:15] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דבעידנא דמתעקר לאו — קא מוקים עשה -/
theorem milah_tzaraat_aseh_overrides_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Shabbat 132b:15] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): בעידנא דמתעקר ללאו — לא קא מוקים עשה -/
theorem no_simultaneous_fulfillment_no_override : asehOverridesLav { simultaneous := false, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Shabbat 132b:9] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האי עשה ולא תעשה הוא -/
theorem aseh_and_lav_prohibition_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_132b

namespace Daf_133a
open Talmud.Semantics.Deontic

/-- [Shabbat 133a:8] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא עשה וידחה לא תעשה -/
theorem reish_lakish_aseh_docheh_when_cannot_fulfill_both : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Shabbat 133a:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אם אתה יכול לקיים שניהם מוטב -/
theorem no_override_when_both_can_be_fulfilled : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Shabbat 133a:13] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואין עשה דוחה את לא תעשה ועשה -/
theorem rav_ashi_aseh_does_not_override_aseh_and_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_133a

namespace Daf_133b
open Talmud.Semantics.Shabbat

/-- [Shabbat 133b:15] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מדקא מחללי עליה שבתא סכנה הוא -/
theorem sakana_overrides_shabbat_standard : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Shabbat 133b:14] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): האי אומנא דלא מייץ -/
theorem sakana_overrides_all_intents_and_shittot : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

/-- [Shabbat 133b:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואישתכח דחבורה הוא דעבד, וענוש כרת -/
theorem no_sakana_standard_act_torah_liable : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_133b

namespace Daf_134b
open Talmud.Semantics.Shabbat

/-- [Shabbat 134b:16] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=2/3): מפני שסכנה הוא לו -/
theorem danger_to_baby_overrides_any_intent : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; cases s <;> cases i <;> rfl

/-- [Shabbat 134b:17] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=2/3): מפני שסכנה היא לו -/
theorem danger_changes_torah_liable_to_required : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_134b

namespace Daf_138a
open Talmud.Semantics.Shabbat

/-- [Shabbat 138a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): שלא יעשה כדרך שהוא עושה בחול -/
theorem shinui_rabbinic_both_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> rfl

/-- [Shabbat 138a:2] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אהלי קבע — לא יעשה, ואם עשה — חייב חטאת -/
theorem permanent_tent_liable_vs_shinui : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 138a:6] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): לא תצא אשה בעיר של זהב, ואם יצאה — חייבת חטאת -/
theorem ir_shel_zahav_carry_liability : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_138a

namespace Daf_139b
open Talmud.Semantics.Shabbat

/-- [Shabbat 139b:4] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): היוצא בטלית שאינה מצוייצת כהילכתה בשבת — חייב חטאת -/
theorem rav_huna_tallit_carry_liable : evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable := by decide +kernel

/-- [Shabbat 139b:3] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): ויוצא לרשות הרבים בשבת -/
theorem carry_out_public_both_directions_liable_regardless_of_four_amot : (evaluateCarry .reshutHayachid .reshutHarabim false true false false = .torahLiable ∧ evaluateCarry .reshutHayachid .reshutHarabim true true false false = .torahLiable ∧ evaluateCarry .reshutHarabim .reshutHayachid false true false false = .torahLiable) := by decide +kernel

end Daf_139b

namespace Daf_140a
open Talmud.Semantics.Shabbat

/-- [Shabbat 140a:13] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): שרה — חייב חטאת -/
theorem shara_standard_chatat : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 140a:14] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): מדרבנן — שלא יעשה כדרך שהוא עושה בחול -/
theorem shara_shinui_rabbinic_not_torah : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false ≠ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false := by decide +kernel

/-- [Shabbat 140a:19] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=2/3): אי לא שתי בשבת — מיסתכן -/
theorem danger_overrides_all_intents : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; cases s <;> cases i <;> rfl

end Daf_140a

namespace Daf_140b
open Talmud.Semantics.Shabbat

/-- [Shabbat 140b:2] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): אי חזיא למאכל בהמה — שרי לטלטולה -/
theorem kishta_fit_for_animal_food_movable : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.notMuktzeh MovePurpose.noNeed = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.noNeed = false := by decide +kernel

/-- [Shabbat 140b:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דבשרא — שרי לטלטולה, דכוורי — אסיר -/
theorem meat_hanging_permitted_fish_forbidden : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.notMuktzeh MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.machmatGufu MovePurpose.forPermittedUse = false := by intro s; cases s <;> decide

/-- [Shabbat 140b:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם כלי קיואי הוא — מותר -/
theorem reed_utensil_permitted_for_use : ∀ s : ShabbatShitta, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true := by intro s; cases s <;> decide

end Daf_140b

namespace Daf_141a
open Talmud.Semantics.Shabbat

/-- [Shabbat 141a:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דילמא אתי לאתויי ארבע אמות בכרמלית -/
theorem karmelit_four_amot_rabbinic : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit true false false false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 141a:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כחו בכרמלית — לא גזרו -/
theorem karmelit_less_than_four_amot_permitted : evaluateCarry ShabbatDomain.karmelit ShabbatDomain.karmelit false false false false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 141a:7] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רבא אמר: כיון דמשני -/
theorem shinui_rabbinic_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 141a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ואם היה מאכל בהמה, או שהיה עליו כר או סדין -/
theorem hay_muktzeh_contrast : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.notMuktzeh MovePurpose.noNeed = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.noNeed = false := by decide +kernel

end Daf_141a

namespace Daf_141b
open Talmud.Semantics.Shabbat

/-- [Shabbat 141b:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שמלאכתו לאיסור, בין לצורך גופו, בין לצורך מקומו — מותר -/
theorem rava_keli_leissur_body_and_place : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true := by decide +kernel

/-- [Shabbat 141b:26] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): כל מלאכה שאין צריך לגופה — פטור עליה -/
theorem shimon_einah_tzrichah_exempt_yehudah_liable : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.einahTzrichahLegufah false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 141b:21] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הוציא תינוק חי וכיס תלוי בצוארו — חייב משום כיס -/
theorem rava_live_child_pouch_carry_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_141b

namespace Daf_142a
open Talmud.Semantics.Shabbat

/-- [Shabbat 142a:3] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): ואילו הוציאן כמות שהן — חייב -/
theorem carry_out_as_is_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 142a:9] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מתניתין — לצורך גופו, ברייתא — לצורך מקומו -/
theorem gufo_and_mekomo_permit_but_no_need_forbids : ∀ s, canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true ∧ canMoveMuktzeh s MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false := by intro s; cases s <;> decide

/-- [Shabbat 142a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מנער את הכר והן נופלות -/
theorem money_cannot_be_moved_directly : ∀ s p, canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; cases s <;> cases p <;> rfl

end Daf_142a

namespace Daf_142b
open Talmud.Semantics.Shabbat

/-- [Shabbat 142b:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל לצורך מקומו — מטלטלו ועודן עליו -/
theorem shabbat_142b_tzorech_mekomo_permitted : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forItsSpace = true := by decide +kernel

/-- [Shabbat 142b:13] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לא שנו אלא לצורך גופו -/
theorem shabbat_142b_tzorech_gufo_vs_no_need : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeissur MovePurpose.toProtectFromLoss = false := by decide +kernel

/-- [Shabbat 142b:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אבל במניח — נעשה בסיס לדבר האסור -/
theorem shabbat_142b_basis_machmat_gufu_immovable : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; rfl

end Daf_142b

namespace Daf_143a
open Talmud.Semantics.Shabbat

/-- [Shabbat 143a:9] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): אתאן לרבי יהודה, דאמר: דבר שאין מתכוין — אסור -/
theorem davar_sheino_mitkaven_yehudah_vs_shimon : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted := by decide +kernel

/-- [Shabbat 143a:10] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): מודה רבי שמעון ב״פסיק רישיה ולא ימות״ -/
theorem pesik_reisha_shimon_concedes : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 143a:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רבי שמעון היא, דלית ליה מוקצה -/
theorem shimon_no_muktzeh_nolad_vs_yehudah : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.nolad MovePurpose.forPermittedUse = true ∧ canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.nolad MovePurpose.forPermittedUse = false := by decide +kernel

end Daf_143a

namespace Daf_146a
open Talmud.Semantics.Shabbat

/-- [Shabbat 146a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ובלבד שלא יתכוין לעשות כלי -/
theorem break_barrel_intent_distinction : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.permitted ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 146a:8] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): לפיתחא קא מכוין, ואסיר -/
theorem intent_for_opening_forbidden : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Shabbat 146a:3] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חוששני לו מחטאת -/
theorem intended_act_liable_both_shittot : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by intro s; cases s <;> rfl

end Daf_146a

namespace Daf_147a
open Talmud.Semantics.Shabbat

/-- [Shabbat 147a:1] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): המנער טליתו בשבת — חייב חטאת -/
theorem shaking_tallit_liable_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 147a:4] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): היוצא בטלית מקופלת מונחת לו על כתיפו בשבת — חייב חטאת -/
theorem carrying_folded_tallit_to_public_liable : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 147a:5] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חנוני היוצא במעות הצרורין לו בסדינו — חייב חטאת -/
theorem shopkeeper_coins_carry_liable_any_person : evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHayachid ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_147a

namespace Daf_151b
open Talmud.Semantics.Shabbat

/-- [Shabbat 151b:8] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): תינוק בן יומו חי מחללין עליו את השבת -/
theorem living_infant_shabbat_desecrated : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

/-- [Shabbat 151b:8] (beraita, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): דוד מלך ישראל מת אין מחללין עליו -/
theorem dead_david_no_desecration : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_151b

namespace Daf_153a
open Talmud.Semantics.Shabbat

/-- [Shabbat 153a:12] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): אתי לאיתויי ארבע אמות ברשות הרבים -/
theorem carry_four_amot_public_domain_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Shabbat 153a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): ושאינן ניטלין בשבת -/
theorem machmat_gufu_never_movable : ∀ (s : ShabbatShitta) (p : MovePurpose), canMoveMuktzeh s MuktzehCategory.machmatGufu p = false := by intro s p; rfl

/-- [Shabbat 153a:11] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): הגיע לחצר החיצונה -/
theorem carry_public_to_private_complete_liable : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_153a

namespace Daf_153b
open Talmud.Semantics.Shabbat

/-- [Shabbat 153b:9] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כל שבגופו חייב חטאת — בחברו פטור אבל אסור -/
theorem rav_papa_gufo_vs_chavero : ∀ s : ShabbatShitta, evaluateMelacha s MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha s MelachaIntent.shenayimSheasuha false = ShabbatVerdict.rabbinicProhibition := by intro s; cases s <;> decide

/-- [Shabbat 153b:11] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): כיון דלית ליה היכירא, אתי למיעבד עקירה והנחה -/
theorem carry_home_akirah_and_shinui : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false true false false = ShabbatVerdict.torahLiable ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHayachid false false false false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Shabbat 153b:4] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): מוליכו פחות פחות מארבע אמות -/
theorem less_than_four_amot_public_domain : evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim false true false false = ShabbatVerdict.permitted ∧ evaluateCarry ShabbatDomain.reshutHarabim ShabbatDomain.reshutHarabim true true false false = ShabbatVerdict.torahLiable := by decide +kernel

end Daf_153b

namespace Daf_154b
open Talmud.Semantics.Shabbat

/-- [Shabbat 154b:3] (kushya, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): נוטל את הכלים הניטלין בשבת -/
theorem shabbat_154b_utensils_may_be_taken : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.keliShemelachtoLeheter MovePurpose.forItsSpace = true ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.forPermittedUse = true := by decide +kernel

/-- [Shabbat 154b:5] (memra, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): מה טבל — דלא חזי ליה -/
theorem shabbat_154b_tevel_like_nonutensil_not_movable : canMoveMuktzeh ShabbatShitta.rYehudah MuktzehCategory.machmatGufu MovePurpose.toProtectFromLoss = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.machmatGufu MovePurpose.forItsSpace = false := by decide +kernel

/-- [Shabbat 154b:9] (terutz, kernel=Shabbat, app_votes=2/3, stmt_votes=1/3): וקמבטל כלי מהיכנו -/
theorem shabbat_154b_bittul_kli_mehechino_no_need : canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.noNeed = false ∧ canMoveMuktzeh ShabbatShitta.rShimon MuktzehCategory.keliShemelachtoLeheter MovePurpose.toProtectFromLoss = true := by decide +kernel

end Daf_154b

end Talmud.Semantics.Corpus.Shabbat
