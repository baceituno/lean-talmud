import Talmud.Semantics.Deontic
import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Makkot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 4 | Verified theorems: 11 -/

namespace Talmud.Semantics.Corpus.Makkot

namespace Daf_3b
open Talmud.Semantics.Status

/-- [Makkot 3b:7] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שלא תשמטני שביעית -/
theorem makkot_3b_shemitta_stipulation_void_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, false⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, false⟩ false = true := by decide +kernel

/-- [Makkot 3b:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכל המתנה על מה שכתוב בתורה – תנאו בטל -/
theorem makkot_3b_against_torah_condition_invalid : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, false⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- [Makkot 3b:10] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שלא תשמטני בשביעית -/
theorem makkot_3b_valid_vs_against_torah_distinction : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, false⟩ false = true := by decide +kernel

end Daf_3b

namespace Daf_18a
open Talmud.Semantics.Deontic

/-- [Makkot 18a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לרבי שמעון לוקה חמש -/
theorem makkot18a_rshimon_batachat_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Makkot 18a:3] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): זר שאכל מן העולה לפני זריקה חוץ לחומה -/
theorem makkot18a_kolel_rshimon_vs_chachamim : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true := by decide +kernel

/-- [Makkot 18a:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כיון שיצא בשר חוץ למחיצתו -/
theorem makkot18a_mosif_blocked_rshimon_fresh_prohibition_holds : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_18a

namespace Daf_20a
open Talmud.Semantics.Deontic

/-- [Makkot 20a:2] (mishnah, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אינו לוקה אלא אחת -/
theorem makkot_20a_first_prohibition_then_plain_layer : prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Makkot 20a:3] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): לוקה שלש -/
theorem makkot_20a_simultaneous_layer_takes_effect_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_20a

namespace Daf_22a
open Talmud.Semantics.Deontic

/-- [Makkot 22a:11] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מושבע ועומד מהר סיני הוא -/
theorem makkot_22a_oath_no_effect_on_sinai_prohibition : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

/-- [Makkot 22a:11] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מגו דחלה עליה שבועה בחול -/
theorem makkot_22a_kolel_chachamim_vs_rshimon : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Makkot 22a:13] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האי תנא איסור כולל לית ליה -/
theorem makkot_22a_tanna_without_issur_kolel : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

end Daf_22a

end Talmud.Semantics.Corpus.Makkot
