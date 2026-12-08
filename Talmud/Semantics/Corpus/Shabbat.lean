import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Shabbat.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 6 | Verified theorems: 16 -/

namespace Talmud.Semantics.Corpus.Shabbat

namespace Daf_17a
open Talmud.Semantics.Authority

/-- [Shabbat 17a:6] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): וגזור שמאי והלל ולא קבלו מינייהו -/
theorem shabbat17a_unspread_decree_repealable : actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .rambam ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true := by decide +kernel

/-- [Shabbat 17a:6] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): ואתו תלמידייהו גזור וקבלו מינייהו -/
theorem shabbat17a_spread_decree_entrenched : actionLawful .rambam ⟨2, 2⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false ∧ actionLawful .rambam ⟨3, 3⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨3, 3⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

/-- [Shabbat 17a:2] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): אני אתקן שיהו דברי חכמים קיימים -/
theorem shabbat17a_akiva_bypass_without_repeal : hasLawfulBypass .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true ∧ actionLawful .strictEntrenchment ⟨1, 1⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨2, 2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

end Daf_17a

namespace Daf_25a
open Talmud.Semantics.Deontic

/-- [Shabbat 25a:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה את לא תעשה ועשה -/
theorem shabbat_25a_aseh_not_override_double : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Shabbat 25a:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קדש חמור — לא כל שכן -/
theorem shabbat_25a_kodesh_chamur_than_simple : Severity.torahSimple.rank < Severity.torahKaret.rank := by decide +kernel

/-- [Shabbat 25a:7] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): תרומה לא ממעיטנא -/
theorem shabbat_25a_teruma_capital_over_karet : Severity.torahKaret.rank < Severity.torahCapital.rank := by decide +kernel

end Daf_25a

namespace Daf_130a
open Talmud.Semantics.Deontic

/-- [Shabbat 130a:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): כל מלאכה שאפשר לעשותה מערב שבת — אינה דוחה את השבת -/
theorem akiva_doable_before_shabbat_never_overrides : ∀ s : Severity, asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := s } = false := by intro s; cases s <;> rfl

/-- [Shabbat 130a:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ומילה שאי אפשר לעשותה מערב שבת דוחה את השבת -/
theorem akiva_milah_cannot_be_done_before_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_130a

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

end Talmud.Semantics.Corpus.Shabbat
