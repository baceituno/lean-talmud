import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Niddah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 8 | Verified theorems: 22 -/

namespace Talmud.Semantics.Corpus.Niddah

namespace Daf_15b
open Talmud.Semantics.MetaRules

/-- [Niddah 15b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק ראתה ספק לא ראתה, ואם תמצא לומר ראתה — אימא טבלה -/
theorem niddah_15b_double_doubt_permits : sfekSfeikaPermits ({ doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } : DoubleDoubt) = true := by decide +kernel

/-- [Niddah 15b:7] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל ודאי ראתה — מי יימר דטבלה -/
theorem niddah_15b_certain_seeing_not_permitted : sfekSfeikaPermits ({ doubt1HasPermittedBranch := false, doubt2HasPermittedBranch := true, independent := true } : DoubleDoubt) = false := by decide +kernel

/-- [Niddah 15b:10] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem niddah_15b_dependent_doubts_no_permit : ∀ d : DoubleDoubt, d.independent = false → sfekSfeikaPermits d = false := by intro d h; simp [sfekSfeikaPermits, h]

end Daf_15b

namespace Daf_18a
open Talmud.Semantics.MetaRules

/-- [Niddah 18a:10] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ולקח מאחת מהן ואינו יודע מאיזה מהן לקח — ספקו אסור -/
theorem niddah_18a_nine_shops_fixed_source_forbidden : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } = false := by decide +kernel

/-- [Niddah 18a:11] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ובנמצא — הלך אחר הרוב -/
theorem niddah_18a_found_follows_majority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Niddah 18a:14] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ובנמצא — הלך אחר הרוב! -/
theorem niddah_18a_nonfixed_standardRov_equals_majority : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_18a

namespace Daf_18b
open Talmud.Semantics.MetaRules

/-- [Niddah 18b:2] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב נשים -/
theorem niddah_18b_follow_rov_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Niddah 18b:11] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): רובא עדיף -/
theorem niddah_18b_rov_beats_competing_source : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_18b

namespace Daf_29a
open Talmud.Semantics.MetaRules

/-- [Niddah 29a:18] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב נשים, ורוב נשים ולד מעליא ילדן -/
theorem niddah_29a_rov_nashim_permits : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide

/-- [Niddah 29a:23] (terutz, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): וזו הואיל ולא טנפה — אתרע לה רובא -/
theorem niddah_29a_rov_undermined_not_permitted : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false := by decide

/-- [Niddah 29a:22] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הלך אחר רוב בהמות, ורוב בהמות ולד מעליא ילדן -/
theorem niddah_29a_rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_29a

namespace Daf_32a
open Talmud.Semantics.MetaRules

/-- [Niddah 32a:4] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): זיל בתר רובא דקטנים -/
theorem niddah_32a_follow_rov_of_minors : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Niddah 32a:4] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ורוב קטנות לאו אילוניות נינהו -/
theorem niddah_32a_rov_nonfixed_permits : ∀ c : EvidenceCase, c.isFixedPlace = false → c.majorityPermitted = true → permittedByEvidence EvidenceRule.standardRov c = true := by intro c h1 h2; simp [permittedByEvidence, h1, h2]

/-- [Niddah 32a:4] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ורוב קטנים לאו סריסים נינהו -/
theorem niddah_32a_rov_differs_from_karov_priority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

end Daf_32a

namespace Daf_33b
open Talmud.Semantics.MetaRules

/-- [Niddah 33b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): והוי ספק ספיקא, ואספק ספיקא לא שרפינן תרומה -/
theorem niddah_33b_sfek_sfeika_permits : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Niddah 33b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק השלימתו ירוק, ספק לא השלימתו -/
theorem niddah_33b_sfek_sfeika_needs_both_branches : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.doubt1HasPermittedBranch = true ∧ d.doubt2HasPermittedBranch = true := by intro d h; cases d with | mk a b c => cases a <;> cases b <;> cases c <;> simp_all [sfekSfeikaPermits]

end Daf_33b

namespace Daf_46b
open Talmud.Semantics.Status

/-- [Niddah 46b:9] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): יתומה שנדרה — בעלה מפר לה -/
theorem orphan_vow_husband_hafarah_after : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Niddah 46b:12] (terutz, kernel=Status, app_votes=2/3, stmt_votes=1/3): בעלה מפר לה כל שעה ושעה -/
theorem hafarah_each_moment_cuts_off : ∀ t : Nat, t < 5 → violatesVow CancelMode.hafarah t t = false := by decide +kernel

/-- [Niddah 46b:13] (kushya, kernel=Status, app_votes=2/3, stmt_votes=2/3): אין בעל מפר בקודמין -/
theorem hafarah_not_retroactive_unlike_hatarah : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

end Daf_46b

namespace Daf_59b
open Talmud.Semantics.MetaRules

/-- [Niddah 59b:8] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): אבל בספק ספקא לא מטמא -/
theorem niddah_59b_sfek_sfeika_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true := by decide +kernel

/-- [Niddah 59b:12] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): כי קאמר רבי מאיר בחד ספקא -/
theorem niddah_59b_single_doubt_not_sfek_sfeika : sfekSfeikaPermits ⟨true, false, true⟩ = false := by decide +kernel

/-- [Niddah 59b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ורבי יוסי בחד ספקא מטהר, בספק ספקא מיבעיא -/
theorem niddah_59b_sfek_sfeika_requires_first_branch : ∀ a b c : Bool, sfekSfeikaPermits ⟨a, b, c⟩ = true → a = true := by decide +kernel

end Daf_59b

end Talmud.Semantics.Corpus.Niddah
