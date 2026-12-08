import Talmud.Semantics.Deontic
import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Shevuot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 7 | Verified theorems: 21 -/

namespace Talmud.Semantics.Corpus.Shevuot

namespace Daf_21b
open Talmud.Semantics.Deontic

/-- [Shevuot 21b:11] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): בכולל דברים המותרין עם דברים האסורין -/
theorem shevuot_21b_kolel_takes_effect_chachamim : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.kolel = true := by decide +kernel

/-- [Shevuot 21b:11] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי שמעון פוטר -/
theorem shevuot_21b_kolel_shimon_vs_chachamim : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.kolel = false ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.kolel = true := by decide +kernel

/-- [Shevuot 21b:11] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מושבע מהר סיני הוא -/
theorem shevuot_21b_plain_oath_no_layer : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rYosi Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false := by decide +kernel

end Daf_21b

namespace Daf_22b
open Talmud.Semantics.Deontic

/-- [Shevuot 22b:9] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מושבע ועומד מהר סיני הוא -/
theorem shevuot_22b_kushya_plain_layer_fails : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Shevuot 22b:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): בכולל דברים המותרין עם דברים האסורין -/
theorem shevuot_22b_terutz_kolel_takes_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

/-- [Shevuot 22b:9] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ורבי שמעון פוטר -/
theorem shevuot_22b_rshimon_rejects_kolel : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

end Daf_22b

namespace Daf_23b
open Talmud.Semantics.Deontic

/-- [Shevuot 23b:17] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): בכולל דברים המותרין עם דברים האסורין -/
theorem kolel_takes_effect_chachamim_not_rshimon : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Shevuot 23b:13] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מושבע ועומד הוא -/
theorem plain_oath_on_forbidden_does_not_take_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Shevuot 23b:11] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חד אמר: אפרטי מיחייב, אכללי לא מיחייב; -/
theorem kolel_dispute_chachamim_vs_ryosi : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel ≠ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.kolel ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

end Daf_23b

namespace Daf_24a
open Talmud.Semantics.Deontic

/-- [Shevuot 24a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבי שמעון לטעמיה דלית ליה איסור כולל -/
theorem rShimon_rejects_kolel_chachamim_accept : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Shevuot 24a:3] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האוכל נבילה ביום הכפורים – פטור -/
theorem nevelah_yom_kippur_rShimon_no_second_layer : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Shevuot 24a:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): באיסור הבא על ידי עצמו לא אמרינן -/
theorem plain_second_prohibition_fails_on_forbidden_but_works_on_permitted : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_24a

namespace Daf_24b
open Talmud.Semantics.Deontic

/-- [Shevuot 24b:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מידי דהוה אאיסור מוסיף -/
theorem shevuot_24b_kolel_like_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

/-- [Shevuot 24b:5] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מיגו דחיילא שבועה אענבים, חיילא נמי אתאנים -/
theorem shevuot_24b_figs_grapes_kolel : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Shevuot 24b:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): בחדא חתיכה, בשתי חתיכות לא אמרינן -/
theorem shevuot_24b_mosif_without_kolel : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_24b

namespace Daf_27b
open Talmud.Semantics.Deontic

/-- [Shevuot 27b:7] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אינו חייב אלא אחת -/
theorem shevuot_27b_second_plain_oath_no_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Shevuot 27b:11] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מיחייב תרתי -/
theorem shevuot_27b_kolel_takes_effect_plain_does_not : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Shevuot 27b:14] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאי משכחת רווחא -/
theorem shevuot_27b_added_scope_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_27b

namespace Daf_28a
open Talmud.Semantics.Status

/-- [Shevuot 28a:2] (terutz, kernel=Status, app_votes=3/3, stmt_votes=3/3): מיגו דמהניא ליה שאלה אכזית בתרא, מהניא ליה שאלה נמי אכזית קמא -/
theorem hatarah_uproots_all_times : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Shevuot 28a:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): אפילו אכלה כולה, נשאל עליה -/
theorem amemar_hatarah_after_eating : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

/-- [Shevuot 28a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואחר כך נשאל על הראשונה -/
theorem hatarah_violation_implies_hafarah_violation : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = true → violatesVow CancelMode.hafarah c a = true := by intro c a h; simp [violatesVow] at h

end Daf_28a

end Talmud.Semantics.Corpus.Shevuot
