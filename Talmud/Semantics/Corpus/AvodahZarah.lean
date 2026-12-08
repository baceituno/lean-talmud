import Talmud.Semantics.Authority
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Avodah Zarah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 7 | Verified theorems: 21 -/

namespace Talmud.Semantics.Corpus.AvodahZarah

namespace Daf_7a
open Talmud.Semantics.Authority

/-- [Avodah Zarah 7a:10] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אם היה אחד מהם גדול מחבירו בחכמה ובמנין -/
theorem az7a_greater_in_both : CourtRank.strictlyGreater ⟨5, 7⟩ ⟨3, 4⟩ = true := by decide +kernel

/-- [Avodah Zarah 7a:10] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ואם לאו — הלך אחר המחמיר -/
theorem az7a_greater_in_one_only_not_enough : CourtRank.strictlyGreater ⟨5, 3⟩ ⟨3, 3⟩ = false ∧ CourtRank.strictlyGreater ⟨3, 5⟩ ⟨3, 3⟩ = false := by decide +kernel

/-- [Avodah Zarah 7a:10] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): בשל תורה הלך אחר המחמיר, בשל סופרים הלך אחר המיקל -/
theorem az7a_torah_vs_rabbinic_repeal : actionLawful RepealReading.rambam ⟨5, 5⟩ ⟨NormSource.torah, ⟨3, 3⟩, true, true, true, false⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨5, 5⟩ ⟨NormSource.rabbinicGezeirah, ⟨3, 3⟩, true, true, true, false⟩ CourtAction.permanentRepeal = true := by decide +kernel

end Daf_7a

namespace Daf_34b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 34b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מפני שרוב עגלים של אותה עיר נשחטין לעבודה זרה -/
theorem unaki_majority_slaughtered_forbidden : permittedByEvidence EvidenceRule.standardRov ⟨false, false, true⟩ = false := by decide +kernel

/-- [Avodah Zarah 34b:8] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה מיעוטא דמיעוטא -/
theorem minority_of_minority_majority_permitted : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true := by decide +kernel

/-- [Avodah Zarah 34b:7] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אי אמרת רוב -/
theorem rov_decides_unless_karov_priority : ∀ m n : Bool, permittedByEvidence EvidenceRule.standardRov ⟨false, m, n⟩ = m ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, m, n⟩ = n := by decide +kernel

end Daf_34b

namespace Daf_35b
open Talmud.Semantics.Authority

/-- [Avodah Zarah 35b:9] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): רבי ובית דינו התירו השמן -/
theorem rabbi_court_repeals_oil_decree : actionLawful RepealReading.rambam ⟨6,6⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment ⟨6,6⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 35b:15] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): פת לא הותרה בבית דין -/
theorem bread_not_repealed_by_equal_court : actionLawful RepealReading.rambam ⟨5,5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨5,5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5,5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.passiveSuspension = true := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.Authority

/-- [Avodah Zarah 36a:4] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חבירו, אלא אם כן גדול הימנו בחכמה ובמנין -/
theorem az36a_greater_in_wisdom_and_number : actionLawful .rambam ⟨2, 2⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = true ∧ actionLawful .rambam ⟨2, 1⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 36a:10] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): חוץ משמונה עשר דבר, שאפילו יבא אליהו ובית דינו אין שומעין לו -/
theorem az36a_eighteen_decrees_no_repeal : actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .permanentRepeal = false ∧ actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨1, 1⟩, true, true, true, false⟩ .passiveSuspension = true := by decide +kernel

/-- [Avodah Zarah 36a:11] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הואיל ופשט איסורו ברוב ישראל -/
theorem az36a_not_spread_allows_repeal : actionLawful .strictEntrenchment ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, false, true, true, false⟩ .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨100, 100⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, true, true, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Avodah Zarah 36a:11] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין גוזרין גזירה על הצבור אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem az36a_public_cannot_endure_allows_repeal : actionLawful .rambam ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true ∧ actionLawful .raavadTosafot ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨1, 1⟩ ⟨.rabbinicGezeirah, ⟨5, 5⟩, true, false, true, false⟩ .permanentRepeal = true := by decide +kernel

end Daf_36a

namespace Daf_41b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 41b:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): התם אימר עבדום אימר לא עבדום -/
theorem az41b_broken_images_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Avodah Zarah 41b:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): עבודה זרה ודאי עבדוה -/
theorem az41b_certain_worship_no_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := false, doubt2HasPermittedBranch := true, independent := true } = false := by decide +kernel

/-- [Avodah Zarah 41b:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem az41b_sfek_sfeika_needs_first_branch : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.doubt1HasPermittedBranch = true := by intro d; cases d with | mk a b c => cases a <;> cases b <;> cases c <;> decide +kernel

end Daf_41b

namespace Daf_70a
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 70a:10] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא גנבי ישראל נינהו -/
theorem az70a_rov_thieves_permit : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Avodah Zarah 70a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה ספק ספיקא -/
theorem az70a_sfek_sfeika_permits : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true := by decide +kernel

/-- [Avodah Zarah 70a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוה ליה ספק ספיקא -/
theorem az70a_sfek_sfeika_requires_independence : ∀ d : DoubleDoubt, sfekSfeikaPermits d = true → d.independent = true := by intro d; rcases d with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

end Daf_70a

namespace Daf_70b
open Talmud.Semantics.MetaRules

/-- [Avodah Zarah 70b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא דאזלי בהדי פולמוסא ישראל נינהו -/
theorem az70b_rov_army_permits : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Avodah Zarah 70b:1] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אימר מגבה דחביתא שקלתיה -/
theorem az70b_rava_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := true } = true ∧ sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := true, independent := false } = false := by decide +kernel

/-- [Avodah Zarah 70b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ישראל נינהו -/
theorem az70b_rov_overrides_karov_nonfixed : ∀ b : Bool, permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := b } = true := by decide +kernel

end Daf_70b

end Talmud.Semantics.Corpus.AvodahZarah
