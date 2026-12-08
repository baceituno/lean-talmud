import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Temurah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 2 | Verified theorems: 5 -/

namespace Talmud.Semantics.Corpus.Temurah

namespace Daf_4b
open Talmud.Semantics.Deontic

/-- [Temurah 4b:7] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אם ישראל הוא מחזיר ואינו לוקה -/
theorem temurah_4b_ones_israel_aseh_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Temurah 4b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ולא אתי חד עשה ועקר תרי לאוי -/
theorem temurah_4b_one_aseh_not_uproot_two_lavs : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Temurah 4b:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כהנים — טעמא אחרינא הוא -/
theorem temurah_4b_kohen_distinct_from_israel : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } ≠ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } := by decide +kernel

end Daf_4b

namespace Daf_15b
open Talmud.Semantics.Authority

/-- [Temurah 15b:9] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הוראת שעה היתה -/
theorem temurah_15b_hora_at_shaah_torah_emergency_not_repeal : ∀ r : RepealReading, actionLawful r (⟨1,1⟩ : CourtRank) (⟨NormSource.torah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.emergencySuspension = true ∧ actionLawful r (⟨1,1⟩ : CourtRank) (⟨NormSource.torah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by intro r; cases r <;> decide +kernel

/-- [Temurah 15b:19] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין מגדלין בהמה דקה בארץ ישראל -/
theorem temurah_15b_gezeirah_entrenched_repeal_readings : actionLawful RepealReading.rambam (⟨1,1⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam (⟨6,6⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment (⟨6,6⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_15b

end Talmud.Semantics.Corpus.Temurah
