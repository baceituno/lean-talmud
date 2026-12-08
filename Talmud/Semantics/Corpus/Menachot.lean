import Talmud.Semantics.Deontic
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Menachot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 4 | Verified theorems: 11 -/

namespace Talmud.Semantics.Corpus.Menachot

namespace Daf_24b
open Talmud.Semantics.Deontic

/-- [Menachot 24b:7] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): התם בבת אחת, הכא בזה אחר זה -/
theorem menachot_24b_simultaneous_vs_sequential : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Menachot 24b:4] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דהויא טומאה חמורה על טומאה קלה -/
theorem menachot_24b_heavier_on_lighter_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.rabbinic Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.rabbinic Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Menachot 24b:5] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דאידי ואידי טומאה קלה -/
theorem menachot_24b_same_level_plain_no_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false := by decide +kernel

end Daf_24b

namespace Daf_31a
open Talmud.Semantics.MetaRules

/-- [Menachot 31a:5] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): קסבר דאורייתא ברובא בטל -/
theorem menachot_31a_rov_permits_when_majority_tithe : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Menachot 31a:8] (terutz, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): אין רוב עמי הארץ מעשרין -/
theorem menachot_31a_no_rov_of_tithers_not_permitted : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false := by decide +kernel

end Daf_31a

namespace Daf_40a
open Talmud.Semantics.Deontic

/-- [Menachot 40a:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אם אתה יכול לקיים את שניהם -/
theorem menachot_40a_both_fulfillable_no_override : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Menachot 40a:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יבוא עשה וידחה את לא תעשה -/
theorem menachot_40a_aseh_overrides_when_conflict : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Menachot 40a:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כל מקום שאתה מוצא עשה ולא תעשה -/
theorem menachot_40a_fulfillable_never_overrides : ∀ c : OverrideCase, c.canFulfillBoth = true → asehOverridesLav c = false := by intro c h; simp [asehOverridesLav, h]

end Daf_40a

namespace Daf_56b
open Talmud.Semantics.Deontic

/-- [Menachot 56b:2] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הכל מודים במחמץ אחר מחמץ שהוא חייב -/
theorem menachot_56b_all_agree_second_leavening : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by intro s; cases s <;> decide

/-- [Menachot 56b:3] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): להביא נותק אחר כורת, שהוא חייב -/
theorem menachot_56b_nasruk_after_karut : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by intro s; cases s <;> decide

/-- [Menachot 56b:4] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): לא נחלקו אלא במטיל מום בבעל מום -/
theorem menachot_56b_blemish_on_blemished_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_56b

end Talmud.Semantics.Corpus.Menachot
