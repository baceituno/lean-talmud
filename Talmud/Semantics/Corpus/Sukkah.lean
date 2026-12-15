import Talmud.Semantics.Status
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sukkah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 25 | Verified theorems: 71 -/

namespace Talmud.Semantics.Corpus.Sukkah

namespace Daf_2a
open Talmud.Semantics.Moed

/-- [Sukkah 2a:1] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ורבי יהודה מכשיר -/
theorem sukkah_over_20_amot_dispute : sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = true := by decide +kernel

/-- [Sukkah 2a:2] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ושאינה גבוהה עשרה טפחים -/
theorem sukkah_basic_disqualifiers : sukkahValid SukkahShitta.chachamim { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 50, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 50, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false := by decide +kernel

/-- [Sukkah 2a:8] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): עד עשרים אמה, אדם יודע שהוא דר בסוכה -/
theorem sukkah_twenty_amot_boundary : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = true := by decide +kernel

end Daf_2a

namespace Daf_2b
open Talmud.Semantics.Moed

/-- [Sukkah 2b:14] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סוכה שהיא גבוהה למעלה מעשרים אמה -/
theorem sukkah_above_20_amot_chachamim_vs_rYehudah : sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 2b:14] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ורבי יהודה מכשיר עד ארבעים וחמשים אמה -/
theorem rYehudah_validates_40_and_50_amot : sukkahValid SukkahShitta.rYehudah { heightTefachim := 240, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 300, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 240, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 300, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 2b:5] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אפילו למעלה מעשרים אמה כשרה -/
theorem chachamim_boundary_20_amot : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_2b

namespace Daf_4a
open Talmud.Semantics.Moed

/-- [Sukkah 4a:5] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אם צלתם מרובה מחמתם — כשרה, ואם לאו — פסולה -/
theorem sukkah_4a_shade_majority_decides : sukkahValid SukkahShitta.chachamim { heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 100, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 4a:5] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): היתה גבוהה מעשרים אמה והוצין יורדין בתוך עשרים אמה -/
theorem sukkah_4a_twenty_amot_boundary : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 4a:15] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): היתה פחותה מעשרה טפחים -/
theorem sukkah_4a_under_ten_invalid : sukkahValid SukkahShitta.chachamim { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_4a

namespace Daf_4b
open Talmud.Semantics.Moed

/-- [Sukkah 4b:4] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): היתה גבוהה מעשרים אמה -/
theorem sukkah_over_twenty_amot : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = false ∧ sukkahValid SukkahShitta.rYehudah ({ heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 4b:17] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ארון תשעה, וכפורת טפח — הרי כאן עשרה -/
theorem sukkah_nine_vs_ten_tefachim : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 9, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = false ∧ sukkahValid SukkahShitta.chachamim ({ heightTefachim := 10, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 4b:6] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): נעץ ארבעה קונדיסין וסיכך על גבן -/
theorem sukkah_posts_without_walls_invalid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 10, wallCount := 0, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = false ∧ sukkahValid SukkahShitta.chachamim ({ heightTefachim := 10, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

end Daf_4b

namespace Daf_5b
open Talmud.Semantics.Moed

/-- [Sukkah 5b:9] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): קרייה רחמנא סככה למעלה מעשרה -/
theorem sukkah_min_height_ten : sukkahValid SukkahShitta.chachamim { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 10, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 5b:12] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אימא סוכה עד דהויא חד סרי ופלגא -/
theorem sukkah_no_need_for_eleven_and_half : ∀ h : Nat, h < 120 → 10 ≤ h → sukkahValid SukkahShitta.chachamim { heightTefachim := h, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 5b:13] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): שיעורין, חציצין, ומחיצין — הלכה למשה מסיני -/
theorem sukkah_wall_count_requirement : sukkahValid SukkahShitta.chachamim { heightTefachim := 10, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 10, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_5b

namespace Daf_6b
open Talmud.Semantics.Moed

/-- [Sukkah 6b:7] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): שתים כהלכתן, ושלישית אפילו טפח -/
theorem sukkah_rabbanan_third_wall_tefach_counts : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 6b:6] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ושאין לה שלש דפנות -/
theorem sukkah_two_walls_invalid : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 6b:7] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=2/3): שלש כהלכתן, ורביעית אפילו טפח -/
theorem sukkah_rshimon_four_walls_valid_both_shittot : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 20, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

end Daf_6b

namespace Daf_7b
open Talmud.Semantics.Moed

/-- [Sukkah 7b:13] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סוכה שהיא גבוהה למעלה מעשרים אמה פסולה -/
theorem sukkah_height_121_yehudah_vs_chachamim : sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = true := by decide +kernel

/-- [Sukkah 7b:13] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סוכה שהיא גבוהה למעלה מעשרים אמה פסולה -/
theorem sukkah_chachamim_height_boundary_120 : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false := by decide +kernel

/-- [Sukkah 7b:6] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ושחמתה מרובה מצלתה — פסולה -/
theorem sukkah_more_sun_than_shade_invalid : sukkahValid SukkahShitta.chachamim { heightTefachim := 100, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 100, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec } = false := by decide +kernel

end Daf_7b

namespace Daf_9b
open Talmud.Semantics.Moed

/-- [Sukkah 9b:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): העושה סוכתו תחת האילן -/
theorem sukkah_under_tree_invalid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 60, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := true : SukkahSpec }) = false ∧ sukkahValid SukkahShitta.rYehudah ({ heightTefachim := 60, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := true : SukkahSpec }) = false := by decide +kernel

/-- [Sukkah 9b:12] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): וקיימא עליונה למעלה מעשרים אמה -/
theorem upper_sukkah_above_twenty_amot_invalid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec }) = false ∧ sukkahValid SukkahShitta.rYehudah ({ heightTefachim := 121, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec }) = true := by decide +kernel

/-- [Sukkah 9b:11] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): וקיימא עליונה בתוך עשרים -/
theorem upper_sukkah_within_twenty_amot_valid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 120, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false : SukkahSpec }) = true := by decide +kernel

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.Moed

/-- [Sukkah 10a:7] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מה הכשרה בעשרה, אף פסולה בעשרה -/
theorem sukkah_ten_tefach_threshold : sukkahValid SukkahShitta.chachamim { heightTefachim := 10, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 10a:1] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): וקיימי תרוייהו בתוך עשרים -/
theorem sukkah_within_twenty_amot : sukkahValid SukkahShitta.chachamim { heightTefachim := 120, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 121, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 10a:1] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ועליונה חמתה מרובה מצלתה -/
theorem sukkah_shade_majority_required : sukkahValid SukkahShitta.chachamim { heightTefachim := 60, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 60, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_10a

namespace Daf_11a
open Talmud.Semantics.Moed

/-- [Sukkah 11a:10] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): כל שהוא מקבל טומאה ואין גידולו מן הארץ — אין מסככין בו -/
theorem sukkah_tumah_schach_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachSusceptibleToTumah = true → sukkahValid s sk = false := by intro s sk h; simp [sukkahValid, h]

/-- [Sukkah 11a:3] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): הישן בכילה בסוכה — לא יצא ידי חובתו -/
theorem sukkah_under_roof_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.underRoofOrTree = true → sukkahValid s sk = false := by intro s sk h; simp [sukkahValid, h]

/-- [Sukkah 11a:9] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ואם היה סיכוך הרבה מהן, או שקצצן — כשרה -/
theorem sukkah_cut_vines_valid_uncut_tumah_invalid : sukkahValid SukkahShitta.chachamim ⟨100, 3, true, true, true, false, false⟩ = true ∧ sukkahValid SukkahShitta.chachamim ⟨100, 3, true, true, true, true, false⟩ = false := by decide +kernel

end Daf_11a

namespace Daf_11b
open Talmud.Semantics.Moed

/-- [Sukkah 11b:14] (memra, kernel=Moed, app_votes=3/3, stmt_votes=2/3): אף סוכה — דבר שאין מקבל טומאה וגידולו מן הארץ -/
theorem sukkah_schach_tumah_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachSusceptibleToTumah = true → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

/-- [Sukkah 11b:16] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=2/3): דבר שאינו מקבל טומאה וגידולו מן הארץ -/
theorem sukkah_schach_not_from_ground_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachFromGround = false → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

/-- [Sukkah 11b:4] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): ולא מן העשוי -/
theorem sukkah_schach_not_detached_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachDetached = false → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

end Daf_11b

namespace Daf_12b
open Talmud.Semantics.Moed

/-- [Sukkah 12b:2] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סככה בחיצין זכרים -/
theorem hatzin_male_valid_female_invalid : sukkahValid .chachamim ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true ∧ sukkahValid .chachamim ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } : SukkahSpec) = false := by decide +kernel

/-- [Sukkah 12b:4] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=2/3): בית קבול העשוי למלאות לא שמיה קיבול -/
theorem susceptible_schach_always_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachSusceptibleToTumah = true → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

/-- [Sukkah 12b:3] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): זכרים כשרה, פשיטא -/
theorem male_hatzin_valid_both_shittot : ∀ s : SukkahShitta, sukkahValid s ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by intro s; cases s <;> decide

end Daf_12b

namespace Daf_13a
open Talmud.Semantics.Moed

/-- [Sukkah 13a:3] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אגד בידי שמים לא שמיה אגד -/
theorem sukkah_13a_heavenly_binding_not_binding : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true ∧ sukkahValid SukkahShitta.rYehudah ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 13a:4] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): איגד בחד לא שמיה אגד -/
theorem sukkah_13a_attached_schach_invalid_detached_valid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := false, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = false ∧ sukkahValid SukkahShitta.chachamim ({ heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

end Daf_13a

namespace Daf_15b
open Talmud.Semantics.Moed

/-- [Sukkah 15b:3] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סככה בבלאי כלים — פסולה -/
theorem sukkah_15b_schach_susceptible_tumah_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachSusceptibleToTumah = true → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

/-- [Sukkah 15b:1] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אמר רבי אמי: במעדיף -/
theorem sukkah_15b_ma_adif_shade_required : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_15b

namespace Daf_16a
open Talmud.Semantics.Moed

/-- [Sukkah 16a:5] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אף היא מקבלת טומאה, ואין מסככין בה -/
theorem sukkah16a_tumah_schach_invalid : sukkahValid SukkahShitta.chachamim (⟨50, 3, true, true, true, true, false⟩ : SukkahSpec) = false ∧ sukkahValid SukkahShitta.chachamim (⟨50, 3, true, true, true, false, false⟩ : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 16a:3] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סככה בבלאי כלים פסולה -/
theorem sukkah16a_belai_kelim_not_from_ground : sukkahValid SukkahShitta.chachamim (⟨50, 3, true, false, true, false, false⟩ : SukkahSpec) = false := by decide +kernel

/-- [Sukkah 16a:9] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מלמטה למעלה, אם גבוה עשרה טפחים — כשרה -/
theorem sukkah16a_ten_tefach_threshold : sukkahValid SukkahShitta.chachamim (⟨10, 3, true, true, true, false, false⟩ : SukkahSpec) = true ∧ sukkahValid SukkahShitta.chachamim (⟨9, 3, true, true, true, false, false⟩ : SukkahSpec) = false := by decide +kernel

end Daf_16a

namespace Daf_19a
open Talmud.Semantics.Moed

/-- [Sukkah 19a:9] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): והא בעינן שלש דפנות -/
theorem sukkah_two_walls_invalid_both_shittot : sukkahValid SukkahShitta.chachamim { heightTefachim := 50, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 50, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 19a:9] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): והא בעינן צלתה מרובה מחמתה -/
theorem sukkah_more_sun_than_shade_invalid : sukkahValid SukkahShitta.chachamim { heightTefachim := 50, wallCount := 3, moreShadeThanSun := false, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.chachamim { heightTefachim := 50, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 19a:9] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): והא בעינן הכשר סוכה -/
theorem sukkah_schach_susceptible_tumah_invalid : sukkahValid SukkahShitta.rYehudah { heightTefachim := 50, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } = false := by decide +kernel

end Daf_19a

namespace Daf_19b
open Talmud.Semantics.Moed

/-- [Sukkah 19b:8] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): עשאה לשכיבה — מקבלת טומאה, ואין מסככין בה -/
theorem sukkah_mat_for_lying_invalid_schach : ∀ s : SukkahShitta, sukkahValid s { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } = false := by intro s; cases s <;> decide

/-- [Sukkah 19b:8] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): לסיכוך — מסככין בה, ואינה מקבלת טומאה -/
theorem sukkah_mat_for_schach_valid : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide

/-- [Sukkah 19b:14] (machloket, kernel=Moed, app_votes=3/3, stmt_votes=1/3): סתם קטנה לשכיבה, ורבי אליעזר סבר: סתם קטנה נמי לסיכוך -/
theorem sukkah_small_mat_default_machloket : sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } ≠ sukkahValid SukkahShitta.chachamim { heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } := by decide

end Daf_19b

namespace Daf_20a
open Talmud.Semantics.Moed

/-- [Sukkah 20a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מחצלת הקנים גדולה, עשאה לשכיבה — מקבלת טומאה, ואין מסככין בה -/
theorem mat_susceptible_tumah_invalid : sukkahValid SukkahShitta.chachamim { heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } = false := by decide +kernel

/-- [Sukkah 20a:3] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אם אינה מקבלת טומאה — מסככין בה -/
theorem eliezer_not_susceptible_valid : sukkahValid SukkahShitta.chachamim { heightTefachim := 100, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 20a:1] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ואין מסככין בה -/
theorem susceptible_schach_always_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.schachSusceptibleToTumah = true → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.Moed

/-- [Sukkah 20b:7] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): והוא דלית ליה גדנפא -/
theorem budya_without_gdanfa_valid_schach : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 20b:3] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=1/3): הא דאית ליה גדנפא, הא דלית ליה גדנפא -/
theorem gdanfa_mat_susceptible_invalid_but_without_valid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := true, underRoofOrTree := false } : SukkahSpec) = false ∧ sukkahValid SukkahShitta.chachamim ({ heightTefachim := 20, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 20b:12] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=1/3): תרגמא שמואל במטה עשרה -/
theorem bed_ten_tefachim_height_threshold : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 10, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true ∧ sukkahValid SukkahShitta.chachamim ({ heightTefachim := 9, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = false := by decide +kernel

end Daf_20b

namespace Daf_22a
open Talmud.Semantics.Moed

/-- [Sukkah 22a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): ושצילתה מרובה מחמתה — כשרה -/
theorem sukkah_more_shade_than_sun_valid : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 40, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

/-- [Sukkah 22a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): ושצילתה מרובה מחמתה — כשרה -/
theorem sukkah_not_more_shade_invalid : ∀ (s : SukkahShitta) (sk : SukkahSpec), sk.moreShadeThanSun = false → sukkahValid s sk = false := by intro s sk h; cases s <;> simp [sukkahValid, h]

/-- [Sukkah 22a:1] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=2/3): המעובה כמין בית -/
theorem sukkah_thick_like_house_valid_both_shittot : sukkahValid SukkahShitta.chachamim ({ heightTefachim := 60, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true ∧ sukkahValid SukkahShitta.rYehudah ({ heightTefachim := 60, wallCount := 4, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } : SukkahSpec) = true := by decide +kernel

end Daf_22a

namespace Daf_22b
open Talmud.Semantics.Moed

/-- [Sukkah 22b:6] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ושצילתה מרובה מחמתה כשרה -/
theorem sukkah_22b_shade_majority_required : sukkahValid SukkahShitta.chachamim ⟨100, 3, true, true, true, false, false⟩ = true ∧ sukkahValid SukkahShitta.chachamim ⟨100, 3, false, true, true, false, false⟩ = false := by decide +kernel

/-- [Sukkah 22b:4] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ובלבד שלא תהא עליונה למעלה מעשרים אמה -/
theorem sukkah_22b_height_bounds_chachamim : sukkahValid SukkahShitta.chachamim ⟨120, 3, true, true, true, false, false⟩ = true ∧ sukkahValid SukkahShitta.chachamim ⟨121, 3, true, true, true, false, false⟩ = false ∧ sukkahValid SukkahShitta.chachamim ⟨9, 3, true, true, true, false, false⟩ = false := by decide +kernel

end Daf_22b

namespace Daf_24a
open Talmud.Semantics.Status

/-- [Sukkah 24a:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): טעמא דרבי יהודה לאו משום דחייש לבקיעת נוד -/
theorem yehuda_no_bereirah_fails_all_levels : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah = false := by decide +kernel

/-- [Sukkah 24a:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אלא לדידך דיש ברירה -/
theorem meir_yesh_bereirah_works_all_levels : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true := by decide +kernel

/-- [Sukkah 24a:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): לדידי לית לי ברירה -/
theorem meir_yehuda_bereirah_dispute : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic ≠ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah ≠ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah := by decide +kernel

end Daf_24a

namespace Daf_24b
open Talmud.Semantics.Moed

/-- [Sukkah 24b:9] (mishnah, kernel=Moed, app_votes=2/3, stmt_votes=1/3): העושה סוכתו בין האילנות והאילנות דפנות לה — כשרה -/
theorem sukkah_between_trees_valid : sukkahValid SukkahShitta.chachamim { heightTefachim := 15, wallCount := 3, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = true := by decide +kernel

/-- [Sukkah 24b:10] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): כל מחיצה שאינה יכולה לעמוד ברוח מצויה — אינה מחיצה -/
theorem unstable_wall_not_counted : sukkahValid SukkahShitta.chachamim { heightTefachim := 15, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false ∧ sukkahValid SukkahShitta.rYehudah { heightTefachim := 15, wallCount := 2, moreShadeThanSun := true, schachFromGround := true, schachDetached := true, schachSusceptibleToTumah := false, underRoofOrTree := false } = false := by decide +kernel

end Daf_24b

namespace Daf_39b
open Talmud.Semantics.TempleAndPurity

/-- [Sukkah 39b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): פטורין מן המעשר -/
theorem sukkah_39b_shemittah_exempt_maaser : ∀ p : ProduceCase, p.isShemittahProduce = true → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Sukkah 39b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): וניקחין מכל אדם בשביעית -/
theorem sukkah_39b_shemittah_flag_decides_obligation : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := true } = false := by decide +kernel

/-- [Sukkah 39b:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): לערלה ולרבעי ולשביעית -/
theorem sukkah_39b_etrog_like_tree_orlah_revai : treeFruitStatus 3 = TreeFruitStatus.orlahForbiddenBenefit ∧ treeFruitStatus 4 = TreeFruitStatus.netaRevaiRedeemable ∧ treeFruitStatus 5 = TreeFruitStatus.ordinaryPermitted := by decide +kernel

end Daf_39b

namespace Daf_41b
open Talmud.Semantics.Status

/-- [Sukkah 41b:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): מתנה על מנת להחזיר -/
theorem matana_al_menat_lehachzir_valid : tenaiValid TenaiShitta.rMeir (TenaiForm.mk true true true true true) = true ∧ tenaiValid TenaiShitta.rChaninaBenGamliel (TenaiForm.mk true true true true true) = true := by decide +kernel

/-- [Sukkah 41b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): נטלו ויצא בו, החזירו — יצא -/
theorem rava_etrog_returned_yatza : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true true) true = true := by decide +kernel

/-- [Sukkah 41b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): לא החזירו — לא יצא -/
theorem rava_etrog_not_returned_lo_yatza : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true true) false = false := by decide +kernel

end Daf_41b

end Talmud.Semantics.Corpus.Sukkah
