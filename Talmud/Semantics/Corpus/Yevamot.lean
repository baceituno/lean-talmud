import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Kashrut
import Talmud.Semantics.FamilyStatus

/-! Layer 2 consensus-verified halakhic theorems for Tractate Yevamot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 66 | Verified theorems: 189 -/

namespace Talmud.Semantics.Corpus.Yevamot

namespace Daf_2a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 2a:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): חמש עשרה נשים פוטרות צרותיהן וצרות צרותיהן מן החליצה ומן הייבום -/
theorem ervah_exempts_from_yibbum_example : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 2a:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): חמש עשרה נשים פוטרות צרותיהן -/
theorem ervah_exempts_general : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

/-- [Yevamot 2a:2] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואלו הן: בתו, ובת בתו, ובת בנו, בת אשתו, -/
theorem ervah_vs_non_ervah_contrast : evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah := by decide +kernel

end Daf_2a

namespace Daf_2b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 2b:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): כשם שבתו פטורה, כך צרתה פטורה -/
theorem ervah_exempts_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 2b:7] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מתה בתו או נתגרשה -/
theorem ervah_gone_cowife_permitted : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 2b:6] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אפילו הן מאה -/
theorem ervah_exempts_general : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_2b

namespace Daf_3a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 3a:7] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): תנא אשת אחיו שלא היה בעולמו -/
theorem brother_not_in_world_not_subject : ∀ e : Bool, Talmud.Semantics.FamilyStatus.evaluateYibbum ⟨true, true, false, e⟩ = Talmud.Semantics.FamilyStatus.YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 3a:11] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כל העולה לייבום -/
theorem required_implies_not_ervah : ∀ a b c d : Bool, Talmud.Semantics.FamilyStatus.evaluateYibbum ⟨a, b, c, d⟩ = Talmud.Semantics.FamilyStatus.YibbumVerdict.yibbumOrChalitzahRequired → d = false := by decide +kernel

/-- [Yevamot 3a:8] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הוה אמינא אסור לייבם -/
theorem ervah_exempts_else_required : Talmud.Semantics.FamilyStatus.evaluateYibbum ⟨true, true, true, true⟩ = Talmud.Semantics.FamilyStatus.YibbumVerdict.exemptByErvah ∧ Talmud.Semantics.FamilyStatus.evaluateYibbum ⟨true, true, true, false⟩ = Talmud.Semantics.FamilyStatus.YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_3a

namespace Daf_3b
open Talmud.Semantics.Deontic

/-- [Yevamot 3b:17] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לא תעשה שיש בו כרת מי דחי -/
theorem aseh_does_not_override_karet_lav : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } : OverrideCase) = false := by decide +kernel

/-- [Yevamot 3b:17] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לא תעשה גרידא מנלן דדחי -/
theorem aseh_overrides_bare_lav : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true := by decide +kernel

/-- [Yevamot 3b:16] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אתי עשה ודחי לא תעשה -/
theorem override_distinguishes_bare_lav_from_karet : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true ∧ asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } : OverrideCase) = false := by decide +kernel

end Daf_3b

namespace Daf_5a
open Talmud.Semantics.Deontic

/-- [Yevamot 5a:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לאו שאין שוה בכל -/
theorem yev5a_simple_lav_overridden : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true := by decide +kernel

/-- [Yevamot 5a:9] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אין עשה דוחה לא תעשה ועשה -/
theorem yev5a_no_override_lav_and_aseh : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } : OverrideCase) = false := by decide +kernel

/-- [Yevamot 5a:7] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קא משמע לן דדחי -/
theorem yev5a_kohanim_override_simple_and_rabbinic : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true ∧ asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } : OverrideCase) = true ∧ asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } : OverrideCase) = false := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.Deontic

/-- [Yevamot 5b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אשכחן דאתי עשה ודחי לא תעשה גרידא -/
theorem aseh_overrides_plain_lav_5b : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Yevamot 5b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא תעשה שיש בו כרת -/
theorem aseh_not_override_karet_lav_5b : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false ∧ Severity.torahSimple.rank < Severity.torahKaret.rank := by decide +kernel

/-- [Yevamot 5b:13] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): יכול יהא כבוד אב ואם דוחה שבת -/
theorem kibud_av_not_override_shabbat_5b : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahCapital } = false := by decide +kernel

end Daf_5b

namespace Daf_6a
open Talmud.Semantics.Deontic

/-- [Yevamot 6a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אלא דקיימא לן דאתי עשה ודחי לא תעשה -/
theorem aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Yevamot 6a:3] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): שאני לאוי דשבת דחמירי -/
theorem aseh_does_not_override_severe_shabbat_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahCapital } = false := by decide +kernel

/-- [Yevamot 6a:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מאי לאו, בבונה וסותר -/
theorem no_override_when_both_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_6a

namespace Daf_6b
open Talmud.Semantics.Deontic

/-- [Yevamot 6b:16] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לא משום דאתי עשה ודחי לא תעשה -/
theorem yevamot_6b_aseh_does_not_override_capital_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahCapital } = false := by decide +kernel

/-- [Yevamot 6b:16] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אבל מיתת בית דין — דחיא שבת מקל וחומר -/
theorem yevamot_6b_capital_lav_never_overridden_by_aseh : ∀ c : OverrideCase, c.lavSeverity = Severity.torahCapital → asehOverridesLav c = false := by intro c h; simp [asehOverridesLav, h]

end Daf_6b

namespace Daf_7a
open Talmud.Semantics.Deontic

/-- [Yevamot 7a:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא תעשה גרידא -/
theorem aseh_overrides_plain_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Yevamot 7a:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא תעשה שיש בו כרת מי שמעת ליה דדחי -/
theorem aseh_does_not_override_karet_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

/-- [Yevamot 7a:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא תעשה שיש בו כרת -/
theorem aseh_no_override_heavy_lav : ∀ s : Severity, 3 ≤ s.rank → asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := s } = false := by intro s h; cases s <;> first | rfl | (exfalso; revert h; decide)

end Daf_7a

namespace Daf_7b
open Talmud.Semantics.Deontic

/-- [Yevamot 7b:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אשת אח דאישתרא -/
theorem yevamot_7b_permitted_base_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahKaret LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahKaret LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.permitted Severity.torahKaret LayerMechanism.plain = true := by decide +kernel

/-- [Yevamot 7b:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): התם חד איסורא — הכא תרי איסורי -/
theorem yevamot_7b_one_vs_two_prohibitions : prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahKaret LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yevamot 7b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מוטב שיבא עשה שיש בו כרת וידחה עשה שאין בו כרת -/
theorem yevamot_7b_aseh_override_severity : asehOverridesLav ⟨true, false, Severity.torahSimple⟩ = true ∧ asehOverridesLav ⟨true, false, Severity.torahKaret⟩ = false := by decide +kernel

end Daf_7b

namespace Daf_8a
open Talmud.Semantics.Deontic

/-- [Yevamot 8a:9] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאין עשה דוחה לא תעשה שיש בו כרת -/
theorem yev8a_rava_aseh_not_docheh_karet : Talmud.Semantics.Deontic.asehOverridesLav ⟨true, false, Talmud.Semantics.Deontic.Severity.torahKaret⟩ = false := by decide +kernel

/-- [Yevamot 8a:18] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאין עשה דוחה לא תעשה שיש בו כרת -/
theorem yev8a_karet_vs_simple_lav_override : Talmud.Semantics.Deontic.asehOverridesLav ⟨true, false, Talmud.Semantics.Deontic.Severity.torahSimple⟩ = true ∧ (∀ a b : Bool, Talmud.Semantics.Deontic.asehOverridesLav ⟨a, b, Talmud.Semantics.Deontic.Severity.torahKaret⟩ = false) := by decide +kernel

/-- [Yevamot 8a:2] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): איסור אחות אשה קדים -/
theorem yev8a_prior_issur_blocks_plain_later : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.plain = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.plain = false := by decide +kernel

end Daf_8a

namespace Daf_9b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 9b:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ואחותה שהיא יבמתה חולצת או מתייבמת -/
theorem ervah_exempts_but_sister_requires_yibbum : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 9b:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אשת אחיו שלא היה בעולמו -/
theorem brother_not_in_world_not_subject : evaluateYibbum ⟨true, true, false, false⟩ = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 9b:11] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אף אשת אחיו שלא היה בעולמו -/
theorem brother_not_alive_always_not_subject : ∀ c : YibbumCase, c.brotherWasAliveBeforeDeath = false → evaluateYibbum c = YibbumVerdict.notSubject := by intro c h; simp [evaluateYibbum, h]

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 10a:7] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מפני שהן נשואות לאחרים צרותיהן מותרות -/
theorem ervah_exempts_cowife_permitted : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 10a:12] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אמו, פעמים פוטרת צרתה, ופעמים אינה פוטרת צרתה -/
theorem mother_sometimes_exempts_sometimes_not : evaluateYibbum ⟨true, true, true, true⟩ ≠ evaluateYibbum ⟨true, true, true, false⟩ := by decide +kernel

/-- [Yevamot 10a:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לאחרים אין, לאחין לא -/
theorem ervah_to_brother_decides_exemption : ∀ b : Bool, evaluateYibbum ⟨true, true, true, b⟩ = (if b then YibbumVerdict.exemptByErvah else YibbumVerdict.yibbumOrChalitzahRequired) := by decide +kernel

end Daf_10a

namespace Daf_10b
open Talmud.Semantics.Deontic

/-- [Yevamot 10b:8] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אינן חייבין לא על החלוצה כרת -/
theorem yevamot_10b_yochanan_lav_vs_reish_lakish_karet : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ Severity.torahSimple ≠ Severity.torahKaret := by decide +kernel

/-- [Yevamot 10b:4] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חייבי לאוין בני חליצה ויבום נינהו -/
theorem yevamot_10b_lav_yibum_override_not_karet : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

end Daf_10b

namespace Daf_11a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 11a:4] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אין לה עליו כלום -/
theorem later_born_brother_not_subject : ∀ c : YibbumCase, c.brotherWasAliveBeforeDeath = false → evaluateYibbum c = YibbumVerdict.notSubject := by intro c h; simp [evaluateYibbum, h]

/-- [Yevamot 11a:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): צריכה חליצה מן האחין -/
theorem born_brother_requires_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 11a:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): צרת סוטה אסורה -/
theorem ervah_exempts_like_arayot : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_11a

namespace Daf_11b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 11b:12] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אם היה חולץ — חולץ לפסולה, ואם היה מייבם — מייבם לכשרה -/
theorem yevamot_11b_one_fit_one_unfit : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired := by decide

/-- [Yevamot 11b:18] (terutz, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): צרתה — או חולצת או מתייבמת -/
theorem yevamot_11b_cowife_exempt_iff_ervah : ∀ d : Bool, (evaluateYibbum ⟨true, true, true, d⟩ = YibbumVerdict.exemptByErvah ↔ d = true) := by decide

end Daf_11b

namespace Daf_13a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 13a:4] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): דבמקום ערוה קיימא -/
theorem tzarah_bemakom_ervah_exempt : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 13a:15] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מפני שנשואות לאחרים — צרותיהן מותרות -/
theorem tzarot_of_married_arayot_permitted : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } ≠ YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 13a:17] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בית שמאי מתירין הצרות לאחים -/
theorem beit_shammai_hillel_tzarot_dispute : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } ≠ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } := by decide +kernel

end Daf_13a

namespace Daf_13b
open Talmud.Semantics.Deontic

/-- [Yevamot 13b:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבא אמר: טעמייהו דבית שמאי דאין איסור חל על איסור. -/
theorem rava_ein_issur_chal_al_issur : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Yevamot 13b:11] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אלא נשא חי ואחר כך נשא מת, אחות אשה קדים! -/
theorem kushya_achot_isha_first_plain_vs_simultaneous : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 13b:12] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הויא לה צרת ערוה שלא במקום מצוה, ושריא. -/
theorem terutz_eshet_ach_does_not_take_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true := by decide +kernel

end Daf_13b

namespace Daf_20a
open Talmud.Semantics.Deontic

/-- [Yevamot 20a:3] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מסתברא שדי היתירא אהיתירא, ושדי איסורא אאיסורא -/
theorem yevamot_20a_permitted_base_takes_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahKaret LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yevamot 20a:5] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): איסור אחותו להיכן אזל -/
theorem yevamot_20a_prior_prohibition_not_displaced : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yevamot 20a:17] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה לא תעשה ועשה -/
theorem yevamot_20a_aseh_does_not_override_aseh_and_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Yevamot 20a:17] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לא תעשה גרידא הוא, יבא עשה וידחה לא תעשה -/
theorem yevamot_20a_aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.Deontic

/-- [Yevamot 20b:16] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אם אתה יכול לקיים שניהם — מוטב, ואם לאו, יבא עשה וידחה את לא תעשה -/
theorem reish_lakish_aseh_docheh_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Yevamot 20b:16] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הכא נמי אפשר בחליצה, דמקיים עשה ולא תעשה -/
theorem chalitza_fulfills_both_no_override : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.rabbinic } = false ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Yevamot 20b:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חייבי כריתות — לא תפסי בהו קדושין -/
theorem karet_not_overridden_and_higher_rank : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

end Daf_20b

namespace Daf_21a
open Talmud.Semantics.Deontic

/-- [Yevamot 21a:1] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): דאין עשה דוחה לא תעשה ועשה -/
theorem yev_21a_no_override_lav_and_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Yevamot 21a:1] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): כיון דאפשר בחליצה -/
theorem yev_21a_no_override_when_chalitzah_possible : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Yevamot 21a:1] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אתי עשה ודחי את לא תעשה -/
theorem yev_21a_aseh_overrides_simple_lav_when_no_alternative : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

/-- [Yevamot 21a:13] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מדרבנן, וקרא אסמכתא בעלמא -/
theorem yev_21a_sheniyot_rabbinic_below_torah : Severity.rabbinic.rank < Severity.torahSimple.rank ∧ Severity.permitted.rank < Severity.rabbinic.rank := by decide +kernel

end Daf_21a

namespace Daf_22a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 22a:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): מי שיש לו אח מכל מקום — זוקק את אשת אחיו ליבום -/
theorem brother_any_source_obligates_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 22a:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מי שיש לו בן מכל מקום — פוטר אשת אביו מן היבום -/
theorem son_any_source_exempts_from_yibbum : ∀ b w : Bool, evaluateYibbum { husbandDiedChildless := false, hasPaternalBrother := true, brotherWasAliveBeforeDeath := b, wifeIsErvahToBrother := w } = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 22a:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לאתויי ממזר -/
theorem mamzer_brother_obligates_unless_ervah : ∀ w : Bool, evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := w } = (if w then YibbumVerdict.exemptByErvah else YibbumVerdict.yibbumOrChalitzahRequired) := by decide +kernel

end Daf_22a

namespace Daf_22b
open Talmud.Semantics.Deontic

/-- [Yevamot 22b:10] (beraita, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חייב משום אחותו ומשום בת אשת אביו -/
theorem rabbis_sister_and_stepdaughter_both_take_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 22b:10] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אינו חייב אלא משום אחותו בלבד -/
theorem ryosi_bar_yehuda_no_second_layer : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

end Daf_22b

namespace Daf_23a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 23a:1] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): חייבי לאוין תפשי בהו קדושין -/
theorem chayavei_lavin_kiddushin_tofsin : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

/-- [Yevamot 23a:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אהובה בנישואיה -/
theorem chayavei_lavin_tofsin_any_shitta_shtar : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by intro s; cases s <;> rfl

/-- [Yevamot 23a:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): בין שאומרים לו לאביך קיים -/
theorem ervah_exempts_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

end Daf_23a

namespace Daf_24a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 24a:12] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אשת אחיו שלא היה בעולמו -/
theorem yevamot_24a_brother_not_in_world_not_subject : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := false, wifeIsErvahToBrother := false } = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 24a:15] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): הא מיעט רחמנא אשת אחיו שלא היה בעולמו -/
theorem yevamot_24a_not_alive_always_not_subject : ∀ c : YibbumCase, c.brotherWasAliveBeforeDeath = false → evaluateYibbum c = YibbumVerdict.notSubject := by intro c h; simp [evaluateYibbum, h]

/-- [Yevamot 24a:14] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ומת אחד מהם -/
theorem yevamot_24a_childless_death_requires_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_24a

namespace Daf_26a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 26a:16] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אסורה על האחד איסור ערוה -/
theorem ervah_never_requires_yibbum : ∀ a b d : Bool, evaluateYibbum ⟨a, b, d, true⟩ ≠ YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 26a:18] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): האסורה לזה מותרת לזה -/
theorem ervah_per_brother_contrast : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 26a:16] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): והשני — אסור בשתיהן -/
theorem second_brother_both_exempt : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ⟨true, true, true, true⟩ ≠ YibbumVerdict.notSubject := by decide +kernel

end Daf_26a

namespace Daf_27b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 27b:6] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): הרי זו כאשת אח שיש לה בנים, ואסורה -/
theorem yevamot_27b_with_children_not_subject : evaluateYibbum { husbandDiedChildless := false, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 27b:7] (terutz, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): איסור אחות אשה דאורייתא -/
theorem yevamot_27b_ervah_exempts : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 27b:8] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): חולצות ולא מתייבמות -/
theorem yevamot_27b_ervah_general_exempt : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c; cases c with | mk a b d e => cases a <;> cases b <;> cases d <;> cases e <;> decide

end Daf_27b

namespace Daf_28a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 28a:8] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): היתה אחת מהן אסורה על האחד איסור ערוה -/
theorem ervah_exempts_from_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 28a:13] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אחותה כשהיא יבמתה — או חולצת או מתייבמת -/
theorem non_ervah_requires_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 28a:8] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): איסור ערוה — אסור בה ומותר באחותה -/
theorem ervah_general_exemption_when_subject : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_28a

namespace Daf_28b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 28b:22] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): היתה אחת מהן אסורה עליו איסור ערוה -/
theorem ervah_exempts_but_sister_not : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 28b:14] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אשת אחיו שלא היה בעולמו -/
theorem brother_not_in_world_not_subject : ∀ a : Bool, evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := false, wifeIsErvahToBrother := a } = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 28b:10] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): האסורה לזה מותרת לזה -/
theorem forbidden_to_one_permitted_to_other : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } ≠ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } := by decide +kernel

end Daf_28b

namespace Daf_31b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 31b:7] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): איכא דמקדש בכספא ואיכא דמקדש בשטרא -/
theorem kiddushin_kesef_and_shtar_both_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Yevamot 31b:13] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ומת אחד מהן -/
theorem yibbum_required_when_childless_brother_no_ervah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_31b

namespace Daf_32a
open Talmud.Semantics.Deontic

/-- [Yevamot 32a:12] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): וסבר רבי יוסי איסור חל על איסור -/
theorem yosi_mosif_vs_shimon : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Yevamot 32a:8] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי שמעון אומר: אינו חייב אלא משום אשת אח בלבד -/
theorem shimon_rejects_all_but_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 32a:11] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): איסור אחות אשה מיתלא תלי וקאי -/
theorem yosi_kolel_differs_from_chachamim : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

end Daf_32a

namespace Daf_32b
open Talmud.Semantics.Deontic

/-- [Yevamot 32b:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מודה רבי יוסי באיסור מוסיף -/
theorem yevamot_32b_rYosi_admits_mosif : prohibitionTakesEffect .rYosi .torahKaret .torahKaret .mosif = true ∧ prohibitionTakesEffect .rShimon .torahKaret .torahKaret .mosif = false := by decide +kernel

/-- [Yevamot 32b:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): האי איסור כולל הוא -/
theorem yevamot_32b_kolel_rejected_by_rYosi : prohibitionTakesEffect .rYosi .torahKaret .torahKaret .kolel = false ∧ prohibitionTakesEffect .chachamim .torahKaret .torahKaret .kolel = true := by decide +kernel

/-- [Yevamot 32b:6] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): זר ששימש בשבת -/
theorem yevamot_32b_hiyya_barkappara_layering : prohibitionTakesEffect .chachamim .torahKaret .torahSimple .mosif = true ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .plain = false := by decide +kernel

end Daf_32b

namespace Daf_33a
open Talmud.Semantics.Deontic

/-- [Yevamot 33a:1] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): באיסור כולל, ואליבא דרבי יוסי -/
theorem yevamot_33a_kolel_rYosi_vs_chachamim : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

/-- [Yevamot 33a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מעיקרא שרי במלאכה ואסור בעבודה -/
theorem yevamot_33a_zar_previously_permitted : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahKaret LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yevamot 33a:4] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קמיפלגי באיסור בבת אחת, ואליבא דרבי יוסי -/
theorem yevamot_33a_bat_achat_rYosi_all_shittot : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahCapital LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahCapital LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahCapital LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 33a:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קמיפלגי באיסור בת אחת, ואליבא דרבי שמעון -/
theorem yevamot_33a_rShimon_bat_achat_not_kolel : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_33a

namespace Daf_33b
open Talmud.Semantics.Deontic

/-- [Yevamot 33b:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ובאיסור כולל הוא דפטר, אבל באיסור בבת אחת — מיחייב -/
theorem rshimon_kolel_exempt_batachat_liable : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 33b:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): השתא רבי יוסי באיסור כולל מיחייב שתים -/
theorem ryosi_batachat_a_fortiori : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 33b:3] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי שמעון אומר: אין כאן אלא משום זרות ובעל מום בלבד -/
theorem yosi_shimon_mosif_dispute : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

end Daf_33b

namespace Daf_34a
open Talmud.Semantics.Deontic

/-- [Yevamot 34a:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאית ליה איסור כולל ואיסור מוסיף ואיסור בת אחת -/
theorem yevamot_34a_chachamim_accept_all_three_layers : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 34a:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): באיסור בת אחת, ואליבא דרבי שמעון -/
theorem yevamot_34a_rshimon_only_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Yevamot 34a:2] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יש אוכל אכילה אחת וחייב עליה ארבע חטאות ואשם אחד -/
theorem yevamot_34a_meir_layers_but_plain_fails : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_34a

namespace Daf_35b
open Talmud.Semantics.Status

/-- [Yevamot 35b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): השתא נמי תגלי מילתא למפרע -/
theorem yochanan_retroactive_clarification_holds : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Yevamot 35b:10] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): תגלי מילתא למפרע לא אמרינן -/
theorem reish_lakish_no_retroactive_clarification : bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Yevamot 35b:6] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): ריש לקיש אמר: צריכה חליצה מן האחין -/
theorem yochanan_reish_lakish_bereirah_dispute : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

end Daf_35b

namespace Daf_39a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 39a:18] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): עליך מצוה: או חלוץ, או ייבם -/
theorem yevamot_39a_gadol_must_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 39a:19] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אלא אומרים לו: עליך מצוה, או חלוץ או ייבם -/
theorem yevamot_39a_delay_does_not_exempt : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = false → evaluateYibbum c = YibbumVerdict.yibbumOrChalitzahRequired := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_39a

namespace Daf_39b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 39b:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אי בעית — חלוץ, אי בעית — ייבם -/
theorem rav_yibbum_or_chalitzah_concrete : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 39b:23] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): רצה — כונסה, רצה — חולץ לה -/
theorem yibbum_or_chalitzah_general : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = false → evaluateYibbum c = YibbumVerdict.yibbumOrChalitzahRequired := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_39b

namespace Daf_41a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 41a:2] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): הרי זו פטורה -/
theorem divorcee_sister_widow_exempt : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 41a:2] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): וכן המגרש את אשתו -/
theorem ervah_exempts_whenever_subject_to_yibbum : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_41a

namespace Daf_43b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 43b:13] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ארבעה אחין נשואין ארבע נשים ומתו -/
theorem yevamot_43b_childless_brother_alive_nonervah_requires_yibbum : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = false → evaluateYibbum c = YibbumVerdict.yibbumOrChalitzahRequired := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

/-- [Yevamot 43b:14] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מי שהיה נשוי לשתי נשים ומת -/
theorem yevamot_43b_two_cowives_both_subject_to_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

end Daf_43b

namespace Daf_44a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 44a:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כל העולה ליבום — עולה לחליצה -/
theorem yibbum_eligible_requires_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 44a:11] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): צרת ערוה דאסר רחמנא למה לי -/
theorem ervah_exempts_from_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 44a:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כל שאין עולה לייבום — אין עולה לחליצה -/
theorem required_implies_not_ervah : ∀ a b c d : Bool, evaluateYibbum ⟨a, b, c, d⟩ = YibbumVerdict.yibbumOrChalitzahRequired → d = false := by decide +kernel

end Daf_44a

namespace Daf_45b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 45b:4] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מה אשת אב דלא תפסי בה קדושין -/
theorem ervah_kiddushin_void_any_shitta : ∀ s : KiddushinShitta, evaluateKiddushin s (KiddushinCase.mk KiddushinMode.biah 0 true true RelationBarrier.chayaveiKaret) = KiddushinOutcome.void := by intro s; cases s <;> decide

/-- [Yevamot 45b:5] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לאחריני תפסי בה קדושין -/
theorem kiddushin_takes_effect_for_others : evaluateKiddushin KiddushinShitta.beitHillel (KiddushinCase.mk KiddushinMode.kesef 1 true true RelationBarrier.none) = KiddushinOutcome.validPermitted := by decide

/-- [Yevamot 45b:4] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אף כל דלא תפסי בה קדושין -/
theorem lavim_valid_but_karet_void : evaluateKiddushin KiddushinShitta.beitHillel (KiddushinCase.mk KiddushinMode.biah 0 true true RelationBarrier.chayaveiLavim) = KiddushinOutcome.validButProhibited ∧ evaluateKiddushin KiddushinShitta.beitHillel (KiddushinCase.mk KiddushinMode.biah 0 true true RelationBarrier.chayaveiKaret) = KiddushinOutcome.void := by decide

end Daf_45b

namespace Daf_47b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 47b:4] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): וכל דבר שחוצץ בטבילה, חוצץ בגר ובעבד משוחרר ובנדה -/
theorem chatzitzah_invalidates_immersion : ∀ m : MikvehCase, m.freeOfChatzitzah = false → mikvehValid m = false := by intro m h; unfold mikvehValid; simp [h]

/-- [Yevamot 47b:4] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): ובמקום שנדה טובלת, שם גר ועבד משוחרר טובלין -/
theorem proper_mikveh_valid_for_convert : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := true, completeImmersion := true } = true := by decide +kernel

/-- [Yevamot 47b:15] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): וקידושיו קידושין -/
theorem apostate_convert_kiddushin_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_47b

namespace Daf_52a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 52a:11] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): נתן לה כסף או שוה כסף -/
theorem yevamot_52a_kesef_one_perutah_hillel_vs_shammai : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Yevamot 52a:11] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אף על פי שאין בו שוה פרוטה -/
theorem yevamot_52a_shtar_needs_no_value : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide

/-- [Yevamot 52a:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): גט דלא מהני באשת איש — לא מהני ביבמה -/
theorem yevamot_52a_invalid_get_not_valid : getValid { writtenLishmah := false, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = false ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Yevamot 52a:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): יבם אחד ויבמה אחת כיצד התרתן -/
theorem yevamot_52a_yibbum_requires_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

end Daf_52a

namespace Daf_52b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 52b:8] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): שהיה עושה חלוצה כערוה -/
theorem akiva_chalutzah_as_ervah_kiddushin_void : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void := by decide +kernel

/-- [Yevamot 52b:9] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בין שקדשה לשום אישות, בין שקדשה לשום יבמות — צריכה הימנו גט -/
theorem sages_kiddushin_after_chalitzah_takes_effect : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

/-- [Yevamot 52b:8] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אבל חכמים אומרים: יש אחר חליצה כלום -/
theorem akiva_vs_sages_differ_on_chalutzah_kiddushin : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } ≠ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } := by decide +kernel

end Daf_52b

namespace Daf_53a
open Talmud.Semantics.Status

/-- [Yevamot 53a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): מר סבר בעינן תנאי כפול, ומר סבר לא בעינן תנאי כפול -/
theorem rabina_tenai_kaful_dispute : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Yevamot 53a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): מר סבר בעינן תנאי כפול -/
theorem rMeir_requires_doubled : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Yevamot 53a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ומר סבר לא בעינן תנאי כפול -/
theorem rChanina_no_doubling_needed : ∀ t : TenaiForm, t.achievable = true → t.notAgainstTorah = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t h1 h2; simp [tenaiValid, h1, h2]

end Daf_53a

namespace Daf_59b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 59b:10] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לא ישא, ואם נשא — נשוי -/
theorem yevamot_59b_nasa_nasui_lav : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) = KiddushinOutcome.validButProhibited := by decide +kernel

/-- [Yevamot 59b:10] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לא ישא, ואם נשא — נשוי -/
theorem yevamot_59b_nasa_nasui_all_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) = KiddushinOutcome.validButProhibited := by intro s; cases s <;> rfl

/-- [Yevamot 59b:11] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אמר רב הונא אמר רב: ומוציא בגט -/
theorem yevamot_59b_motzi_begit : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) = KiddushinOutcome.validButProhibited ∧ getValid ({ writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = true := by decide +kernel

end Daf_59b

namespace Daf_60a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 60a:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): בוגרת ומוכת עץ — לא ישא, ואם נשא — נשוי -/
theorem yevamot_60a_prohibited_but_married : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

/-- [Yevamot 60a:4] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אנוסת חבירו ומפותת חבירו — לא ישא. ואם נשא -/
theorem yevamot_60a_raped_seduced_takes_effect_any_shitta : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited ∧ evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void := by intro s; cases s <;> exact ⟨rfl, rfl⟩

end Daf_60a

namespace Daf_61a
open Talmud.Semantics.Deontic

/-- [Yevamot 61a:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ואין עשה דוחה לא תעשה ועשה -/
theorem aseh_does_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Yevamot 61a:10] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יבא עשה וידחה את לא תעשה -/
theorem aseh_overrides_simple_lav_betrothal_kushya : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Yevamot 61a:10] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): בשלמא מן הנשואין, עשה ולא תעשה הוא -/
theorem no_override_for_double_regardless_of_fulfillment : ∀ b : Bool, asehOverridesLav { simultaneous := true, canFulfillBoth := b, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_61a

namespace Daf_79a
open Talmud.Semantics.Authority

/-- [Yevamot 79a:7] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): מוטב שתעקר אות אחת מן התורה, ואל יתחלל שם שמים בפרהסיא -/
theorem torah_emergency_suspension_lawful_all_readings : ∀ (r : RepealReading) (c : CourtRank), actionLawful r c ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .emergencySuspension = true := by intro r c; cases r <;> rfl

/-- [Yevamot 79a:7] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): לא יומתו אבות על בנים -/
theorem torah_permanent_repeal_blocked_but_bypass_exists : actionLawful .rambam ⟨100, 100⟩ ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false ∧ hasLawfulBypass .rambam ⟨100, 100⟩ ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

/-- [Yevamot 79a:9] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): מוטב שתעקר אות אחת מן התורה, ויתקדש שם שמים בפרהסיא -/
theorem torah_sanctification_emergency_not_expropriation : actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .torah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .emergencySuspension = true ∧ actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .torah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .monetaryExpropriation = false := by decide +kernel

end Daf_79a

namespace Daf_82a
open Talmud.Semantics.Kashrut

/-- [Yevamot 82a:1] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): רבי יהודה לטעמיה, דאמר: מין במינו לא בטיל -/
theorem yevamot_82a_min_bemino_lo_batel : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Yevamot 82a:9] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): וכל דבר שיש לו מתירין — אפילו באלף לא בטיל -/
theorem yevamot_82a_davar_sheyesh_lo_matirin : mixturePermitted BitulShitta.chachamim ⟨1000, 1, false, false, true, false, false⟩ = false := by decide +kernel

/-- [Yevamot 82a:2] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חתיכה של חטאת טהורה שנתערבה במאה חתיכות של חולין טהורות לא תעלה -/
theorem yevamot_82a_hundred_pieces_same_species_dispute : mixturePermitted BitulShitta.chachamim ⟨100, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨100, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_82a

namespace Daf_82b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 82b:4] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מקוה שיש בו ארבעים סאה מכוונות -/
theorem mikveh_forty_seah_valid : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := true, completeImmersion := true } = true := by decide +kernel

/-- [Yevamot 82b:4] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): נתן סאה ונטל סאה -/
theorem mikveh_thirty_nine_seah_invalid : mikvehValid { seahVolume := 39, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 0, freeOfChatzitzah := true, completeImmersion := true } = false := by decide +kernel

/-- [Yevamot 82b:4] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מקוה שיש בו ארבעים סאה מכוונות -/
theorem mikveh_three_logs_drawn_invalid : mikvehValid { seahVolume := 40, naturallyCollected := true, drawnWaterLogsAddedBefore40 := 3, freeOfChatzitzah := true, completeImmersion := true } = false := by decide +kernel

end Daf_82b

namespace Daf_84a
open Talmud.Semantics.Deontic

/-- [Yevamot 84a:14] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אבל קידש — אתי עשה ודוחה לא תעשה -/
theorem yevamot_84a_kiddushin_aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Yevamot 84a:14] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דהוה ליה עשה ולא תעשה -/
theorem yevamot_84a_nisuin_double_lav_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Yevamot 84a:14] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ולא אתי עשה ודחי לא תעשה -/
theorem yevamot_84a_no_override_for_severe_lav : ∀ s ∈ [Severity.torahDouble, Severity.torahKaret, Severity.torahCapital], asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := s } = false := by decide +kernel

end Daf_84a

namespace Daf_89b
open Talmud.Semantics.Authority

/-- [Yevamot 89b:4] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=2/3): וכי בית דין מתנין לעקור דבר מן התורה -/
theorem torah_norm_no_permanent_repeal : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → actionLawful r c n CourtAction.permanentRepeal = false := by intro r c n h; simp [actionLawful, h]

/-- [Yevamot 89b:10] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=2/3): הפקר בית דין הפקר -/
theorem hefker_beit_din_monetary_torah : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → n.monetaryOnly = true → actionLawful r c n CourtAction.monetaryExpropriation = true := by intro r c n h hm; simp [actionLawful, h, hm]

end Daf_89b

namespace Daf_90a
open Talmud.Semantics.Authority

/-- [Yevamot 90a:10] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): שב ואל תעשה שאני -/
theorem yev90a_shev_vael_taaseh_torah : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → actionLawful r c n CourtAction.passiveSuspension = true := by intro r c n h; simp [actionLawful, h]

/-- [Yevamot 90a:8] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): דמדאורייתא ארצויי מרצה -/
theorem yev90a_torah_no_permanent_repeal : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → actionLawful r c n CourtAction.permanentRepeal = false := by intro r c n h; simp [actionLawful, h]

/-- [Yevamot 90a:10] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): סוף סוף קמתעקרא אכילת בשר -/
theorem yev90a_torah_has_lawful_bypass : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → hasLawfulBypass r c n = true := by intro r c n h; simp [hasLawfulBypass, allActions, actionLawful, h]

end Daf_90a

namespace Daf_90b
open Talmud.Semantics.Authority

/-- [Yevamot 90b:5] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אליו תשמעון -/
theorem yevamot_90b_eliyahu_emergency_suspension_not_repeal : ∀ r : RepealReading, (actionLawful r ⟨1, 1⟩ { source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .emergencySuspension = true ∧ actionLawful r ⟨1, 1⟩ { source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false) := by intro r; cases r <;> exact ⟨rfl, rfl⟩

/-- [Yevamot 90b:10] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אלא לעשות סייג לתורה -/
theorem yevamot_90b_sayag_entrenched_but_bypassable : actionLawful .strictEntrenchment ⟨9, 9⟩ { source := .rabbinicGezeirah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false ∧ actionLawful .strictEntrenchment ⟨9, 9⟩ { source := .rabbinicGezeirah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .emergencySuspension = true ∧ hasLawfulBypass .strictEntrenchment ⟨9, 9⟩ { source := .rabbinicGezeirah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } = true := by decide +kernel

/-- [Yevamot 90b:8] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ואפקעינהו רבנן לקידושין -/
theorem yevamot_90b_hefker_beit_din_monetary_only : actionLawful .rambam ⟨1, 1⟩ { source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } .monetaryExpropriation = true ∧ actionLawful .rambam ⟨1, 1⟩ { source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .monetaryExpropriation = false := by decide +kernel

end Daf_90b

namespace Daf_92b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 92b:1] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מנין שאין קדושין תופסין ביבמה -/
theorem rav_no_kiddushin_on_yevama_barrier : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Yevamot 92b:2] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בעניותינו, צריכה גט -/
theorem shmuel_doubt_lav_vs_no_tofsin : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void ∧ KiddushinOutcome.validButProhibited ≠ KiddushinOutcome.void := by decide +kernel

/-- [Yevamot 92b:4] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): נותן לה שני גט, והותרה לו -/
theorem israel_yevama_two_gittin_valid_get : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

end Daf_92b

namespace Daf_96a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 96a:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הרי היא כאשת איש, ולא תפסי בה קדושין -/
theorem rav_yevamah_kiddushin_void : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> rfl

/-- [Yevamot 96a:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אינה כאשת איש, ותפסי בה קדושין -/
theorem shmuel_yevamah_kiddushin_takes_effect : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) = KiddushinOutcome.validButProhibited := by intro s; cases s <;> rfl

/-- [Yevamot 96a:2] (machloket, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): בקדושין תופסין ביבמה קמיפלגי -/
theorem rav_shmuel_kiddushin_yevamah_differ : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) ≠ evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) := by decide +kernel

end Daf_96a

namespace Daf_98b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 98b:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואחין מן האב — מייבמין -/
theorem paternal_brother_yibbum_required : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide

/-- [Yevamot 98b:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אחין מן האם — חולצין -/
theorem maternal_only_brother_not_subject_to_yibbum : ∀ c : YibbumCase, c.hasPaternalBrother = false → evaluateYibbum c = YibbumVerdict.notSubject := by intro c h; simp [evaluateYibbum, h]

end Daf_98b

namespace Daf_99a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 99a:10] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בני הכלה חולצין ולא מייבמין -/
theorem yevamot_99a_bnei_kalla_safek_ervah : evaluateYibbum ({ husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } : YibbumCase) = YibbumVerdict.exemptByErvah ∧ evaluateYibbum ({ husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } : YibbumCase) = YibbumVerdict.yibbumOrChalitzahRequired ∧ YibbumVerdict.exemptByErvah ≠ YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 99a:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בני הזקנה או חולצין או מייבמין -/
theorem yevamot_99a_bnei_zekena_safek_subject : evaluateYibbum ({ husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } : YibbumCase) = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum ({ husbandDiedChildless := true, hasPaternalBrother := false, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } : YibbumCase) = YibbumVerdict.notSubject := by decide +kernel

end Daf_99a

namespace Daf_109a
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 109a:13] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): הלזו תצא משום אחות אשה -/
theorem yevamot_109a_achot_isha_exempt : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 109a:10] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): או חולצת או מתייבמת -/
theorem yevamot_109a_chalitzah_or_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 109a:15] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ותצא הלזו משום אחות אשה -/
theorem yevamot_109a_ervah_general_exemption : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [evaluateYibbum, h1, h2, h3, h4]

end Daf_109a

namespace Daf_110b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 110b:9] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי אלו פטורות מן החליצה ומן הייבום -/
theorem sisters_exempt_from_yibbum_and_chalitzah : evaluateYibbum ⟨true, true, true, true⟩ = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 110b:9] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואם היו נכריות — יכנוסו -/
theorem unrelated_wives_remain_subject_to_yibbum : evaluateYibbum ⟨true, true, true, false⟩ = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 110b:4] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): תצא משום אחות אשה -/
theorem ervah_exempts_whenever_otherwise_subject : ∀ a b c : Bool, a = true → b = true → c = true → evaluateYibbum ⟨a, b, c, true⟩ = YibbumVerdict.exemptByErvah := by decide +kernel

end Daf_110b

namespace Daf_111b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 111b:17] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הרי היא כאשת אח שיש לו בנים, ואסורה -/
theorem yevamah_not_fit_like_wife_of_brother_with_children : evaluateYibbum { husbandDiedChildless := false, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.notSubject := by decide +kernel

/-- [Yevamot 111b:16] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): להקים לאחיו שם -/
theorem yibbum_requires_childless_husband : ∀ c : YibbumCase, c.husbandDiedChildless = false → evaluateYibbum c = YibbumVerdict.notSubject := by intro c h; simp [evaluateYibbum, h]

/-- [Yevamot 111b:18] (terutz, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): כי ישבו אחים יחדו -/
theorem yibbum_applies_with_infant_brother : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_111b

namespace Daf_112b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 112b:9] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי אלו פטורין מן החליצה ומן הייבום -/
theorem yevamot_112b_sisters_exempt : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 112b:15] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): או חולץ או מייבם -/
theorem yevamot_112b_strangers_yibbum_or_chalitzah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 112b:10] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): תצא משום אחות אשה -/
theorem yevamot_112b_ervah_always_exempts : ∀ c : YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → evaluateYibbum c = YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; unfold evaluateYibbum; simp [h1, h2, h3, h4]

end Daf_112b

namespace Daf_114b
open Talmud.Semantics.FamilyStatus

/-- [Yevamot 114b:3] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): תצא משום אחות אשה -/
theorem yevamot_114b_wife_sister_ervah_exempt : Talmud.Semantics.FamilyStatus.evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = Talmud.Semantics.FamilyStatus.YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Yevamot 114b:6] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואשת אחיו בחליצה -/
theorem yevamot_114b_no_ervah_requires_chalitzah : Talmud.Semantics.FamilyStatus.evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = Talmud.Semantics.FamilyStatus.YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

/-- [Yevamot 114b:8] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): תצא משום אחות אשתו -/
theorem yevamot_114b_ervah_general_exempt : ∀ c : Talmud.Semantics.FamilyStatus.YibbumCase, c.husbandDiedChildless = true → c.hasPaternalBrother = true → c.brotherWasAliveBeforeDeath = true → c.wifeIsErvahToBrother = true → Talmud.Semantics.FamilyStatus.evaluateYibbum c = Talmud.Semantics.FamilyStatus.YibbumVerdict.exemptByErvah := by intro c h1 h2 h3 h4; simp [Talmud.Semantics.FamilyStatus.evaluateYibbum, h1, h2, h3, h4]

end Daf_114b

namespace Daf_119a
open Talmud.Semantics.MetaRules

/-- [Yevamot 119a:4] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הלך אחר רוב נשים, ורוב נשים מתעברות ויולדות -/
theorem yevamot_119a_rov_nashim_permits : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Yevamot 119a:8] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): זיל בתר רובא דקטנים, ורוב קטנים לאו סריסי נינהו -/
theorem yevamot_119a_rabbanan_follow_rov_not_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Yevamot 119a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): סמוך מיעוטא דמפילות למחצה נקבות -/
theorem yevamot_119a_double_doubt_independence : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true ∧ sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := false } = false := by decide +kernel

end Daf_119a

end Talmud.Semantics.Corpus.Yevamot
