import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bekhorot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 3 | Verified theorems: 7 -/

namespace Talmud.Semantics.Corpus.Bekhorot

namespace Daf_19b
open Talmud.Semantics.MetaRules

/-- [Bekhorot 19b:8] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הלך אחר רוב בהמות -/
theorem bekhorot_19b_rov_behemot_permits : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true := by decide +kernel

/-- [Bekhorot 19b:12] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): זיל בתר רובא קטנים -/
theorem bekhorot_19b_rov_beats_karov_not_vice_versa : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

/-- [Bekhorot 19b:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): לא אזלי רבנן בתר רובא -/
theorem bekhorot_19b_fixed_blocks_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

end Daf_19b

namespace Daf_46a
open Talmud.Semantics.Status

/-- [Bekhorot 46a:2] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): על דעת הרבים אין לו הפרה -/
theorem amemar_da_at_rabbim_no_hafara : ∀ c a : Nat, violatesVow CancelMode.none c a = true := by intro c a; rfl

/-- [Bekhorot 46a:2] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): אבל לדבר מצוה יש לו הפרה -/
theorem amemar_mitzvah_hafara_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.none 2 2 = true := by decide +kernel

end Daf_46a

namespace Daf_57a
open Talmud.Semantics.Status

/-- [Bekhorot 57a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ואם אמרת יש ברירה -/
theorem yesh_bereirah_works_at_all_levels : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Bekhorot 57a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ליברור חד מינייהו לבהדי כלב ולשקול -/
theorem only_yesh_bereirah_valid_in_torah_law : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

end Daf_57a

end Talmud.Semantics.Corpus.Bekhorot
