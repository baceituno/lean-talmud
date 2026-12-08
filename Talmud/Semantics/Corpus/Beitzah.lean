import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Beitzah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 11 | Verified theorems: 33 -/

namespace Talmud.Semantics.Corpus.Beitzah

namespace Daf_3b
open Talmud.Semantics.MetaRules

/-- [Beitzah 3b:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל ספיקא דאורייתא לחומרא -/
theorem beitzah_3b_safek_deoraita_lechumra_fixed : permittedByEvidence EvidenceRule.standardRov ⟨true, true, true⟩ = false ∧ permittedByEvidence EvidenceRule.karovPriority ⟨true, true, true⟩ = false := by decide +kernel

/-- [Beitzah 3b:7] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל ספיקא דרבנן לקולא -/
theorem beitzah_3b_safek_derabanan_sfek_sfeika : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Beitzah 3b:10] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ותבטל ברובא -/
theorem beitzah_3b_rov_vs_karov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_3b

namespace Daf_4b
open Talmud.Semantics.Authority

/-- [Beitzah 4b:12] (kushya, kernel=Authority, app_votes=2/3, stmt_votes=1/3): והשתא דידעינן בקביעא דירחא, מאי טעמא עבדינן תרי יומי -/
theorem beitzah_4b_lapsed_reason_repeal_readings : actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = true ∧ actionLawful .rambam ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = false ∧ actionLawful .strictEntrenchment ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, false, false⟩ .permanentRepeal = false := by decide +kernel

/-- [Beitzah 4b:12] (terutz, kernel=Authority, app_votes=2/3, stmt_votes=1/3): הזהרו במנהג אבותיכם בידיכם -/
theorem beitzah_4b_reason_holds_no_repeal_but_suspension : actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, true, false⟩ .permanentRepeal = false ∧ actionLawful .raavadTosafot ⟨1,1⟩ ⟨.rabbinicTakkanah, ⟨5,5⟩, true, true, true, false⟩ .passiveSuspension = true := by decide +kernel

end Daf_4b

namespace Daf_5a
open Talmud.Semantics.Authority

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): צריך מנין אחר להתירו -/
theorem beitzah_5a_equal_court_cannot_repeal : actionLawful RepealReading.rambam (⟨5, 5⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הוי דבר שבמנין -/
theorem beitzah_5a_greater_court_can_repeal : actionLawful RepealReading.rambam (⟨6, 6⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

/-- [Beitzah 5a:6] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): וכל דבר שבמנין -/
theorem beitzah_5a_wiser_but_not_larger_cannot_repeal : actionLawful RepealReading.rambam (⟨6, 5⟩ : CourtRank) (⟨NormSource.rabbinicTakkanah, ⟨5, 5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.Authority

/-- [Beitzah 5b:6] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): והא כרם רבעי דרבנן -/
theorem beitzah_rabbinic_repeal_needs_greater_court : actionLawful RepealReading.rambam ⟨3,3⟩ { source := NormSource.rabbinicGezeirah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨2,2⟩ { source := NormSource.rabbinicGezeirah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

/-- [Beitzah 5b:5] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): דבר שבמנין — צריך מנין אחר להתירו -/
theorem beitzah_torah_norm_no_permanent_repeal : actionLawful RepealReading.rambam ⟨9,9⟩ { source := NormSource.torah, enactingCourt := ⟨1,1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨9,9⟩ { source := NormSource.torah, enactingCourt := ⟨1,1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } CourtAction.passiveSuspension = true := by decide +kernel

/-- [Beitzah 5b:9] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אף מתקנת רבן יוחנן בן זכאי ואילך ביצה אסורה -/
theorem beitzah_lapsed_reason_readings_diverge : actionLawful RepealReading.raavadTosafot ⟨2,2⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨2,2⟩ { source := NormSource.rabbinicTakkanah, enactingCourt := ⟨2,2⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } CourtAction.permanentRepeal = false := by decide +kernel

end Daf_5b

namespace Daf_8b
open Talmud.Semantics.Deontic

/-- [Beitzah 8b:5] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): אתי עשה ודחי את לא תעשה כגון מילה בצרעת -/
theorem milah_betzaraat_aseh_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Beitzah 8b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): הכא, בעידנא דקא מעקר לאו — לא מוקים עשה -/
theorem no_simultaneity_no_override : asehOverridesLav { simultaneous := false, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Beitzah 8b:7] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יום טוב עשה ולא תעשה הוא — ואין עשה דוחה את לא תעשה ועשה -/
theorem yom_tov_double_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_8b

namespace Daf_10a
open Talmud.Semantics.Status

/-- [Beitzah 10a:14] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכי תימא בית הלל לית להו ברירה -/
theorem beitzah_10a_hillel_has_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 10a:17] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכן אמר רבי אושעיא: לטהר את הפתחים מכאן ולהבא -/
theorem beitzah_10a_oshaya_ein_bereirah_torah : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 10a:17] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): מכאן ולהבא — אין, למפרע — לא -/
theorem beitzah_10a_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Beitzah 10a:18] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבא אמר: לעולם למפרע -/
theorem beitzah_10a_rava_retroactive_even_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

end Daf_10a

namespace Daf_10b
open Talmud.Semantics.MetaRules

/-- [Beitzah 10b:5] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_beats_karov_chanina : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Beitzah 10b:5] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Beitzah 10b:7] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הא איכא חד דמערב בהו -/
theorem mixed_branch_blocks_double_doubt : sfekSfeikaPermits { doubt1HasPermittedBranch := true, doubt2HasPermittedBranch := false, independent := true } = false := by decide +kernel

end Daf_10b

namespace Daf_11a
open Talmud.Semantics.MetaRules

/-- [Beitzah 11a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem rov_beats_karov_nonfixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Beitzah 11a:2] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב וקרוב — הלך אחר הרוב -/
theorem karov_priority_differs_from_rov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Beitzah 11a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב — הלך אחר הרוב -/
theorem standard_rov_follows_majority : ∀ m n : Bool, permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := m, nearestPermitted := n } = m := by decide +kernel

end Daf_11a

namespace Daf_37b
open Talmud.Semantics.Status

/-- [Beitzah 37b:9] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי קא סבר יש ברירה — אפילו בהמה תשתרי -/
theorem rav_dilemma_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 37b:11] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): רבי הושעיא אמר: יש ברירה. ורבי יוחנן אמר: אין ברירה. -/
theorem hoshaya_yochanan_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Beitzah 37b:17] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): בדאורייתא, אבל בדרבנן — אית ליה -/
theorem ein_bereirah_rabbinic_only : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.Status

/-- [Beitzah 38a:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=3/3): בדאורייתא, אבל בדרבנן -/
theorem oshaya_bereirah_torah_vs_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 38a:2] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): לית ליה לרבי יוחנן ברירה -/
theorem never_bereirah_fails_rabbinic_unlike_oshaya : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 38a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הלכה כרבי אושעיא -/
theorem halakha_like_oshaya_differs_from_yesh : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true := by decide +kernel

end Daf_38a

namespace Daf_39b
open Talmud.Semantics.Status

/-- [Beitzah 39b:5] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): וסבר רב נחמן יש ברירה -/
theorem yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Beitzah 39b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין אומר: זה חלקו המגיעו משעה ראשונה לכך -/
theorem ein_bereirah_fails_in_torah_law : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Beitzah 39b:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מר סבר: קנה, ומר סבר: לא קנה -/
theorem yesh_vs_ein_bereirah_differ_only_in_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic := by decide +kernel

end Daf_39b

end Talmud.Semantics.Corpus.Beitzah
