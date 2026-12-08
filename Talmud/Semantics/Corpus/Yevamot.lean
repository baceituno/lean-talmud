import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Yevamot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 28 | Verified theorems: 83 -/

namespace Talmud.Semantics.Corpus.Yevamot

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

namespace Daf_10b
open Talmud.Semantics.Deontic

/-- [Yevamot 10b:8] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אינן חייבין לא על החלוצה כרת -/
theorem yevamot_10b_yochanan_lav_vs_reish_lakish_karet : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ Severity.torahSimple ≠ Severity.torahKaret := by decide +kernel

/-- [Yevamot 10b:4] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חייבי לאוין בני חליצה ויבום נינהו -/
theorem yevamot_10b_lav_yibum_override_not_karet : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

end Daf_10b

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

namespace Daf_22b
open Talmud.Semantics.Deontic

/-- [Yevamot 22b:10] (beraita, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חייב משום אחותו ומשום בת אשת אביו -/
theorem rabbis_sister_and_stepdaughter_both_take_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Yevamot 22b:10] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אינו חייב אלא משום אחותו בלבד -/
theorem ryosi_bar_yehuda_no_second_layer : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

end Daf_22b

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

namespace Daf_53a
open Talmud.Semantics.Status

/-- [Yevamot 53a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): מר סבר בעינן תנאי כפול, ומר סבר לא בעינן תנאי כפול -/
theorem rabina_tenai_kaful_dispute : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Yevamot 53a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): מר סבר בעינן תנאי כפול -/
theorem rMeir_requires_doubled : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Yevamot 53a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ומר סבר לא בעינן תנאי כפול -/
theorem rChanina_no_doubling_needed : ∀ t : TenaiForm, t.achievable = true → t.notAgainstTorah = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t h1 h2; simp [tenaiValid, h1, h2]

end Daf_53a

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
