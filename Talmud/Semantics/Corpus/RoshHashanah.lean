import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Rosh Hashanah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 3 | Verified theorems: 8 -/

namespace Talmud.Semantics.Corpus.RoshHashanah

namespace Daf_29b
open Talmud.Semantics.Authority

/-- [Rosh Hashanah 29b:8] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אי מדאורייתא היא, במקדש היכי תקעינן -/
theorem torah_norm_no_repeal_but_suspendable : actionLawful RepealReading.rambam ⟨5, 5⟩ (⟨NormSource.torah, ⟨1, 1⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨5, 5⟩ (⟨NormSource.torah, ⟨1, 1⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.passiveSuspension = true := by decide +kernel

/-- [Rosh Hashanah 29b:10] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ורבנן הוא דגזור ביה כדרבה -/
theorem gezeirah_repealable_only_by_greater_court_rambam : actionLawful RepealReading.rambam ⟨4, 4⟩ (⟨NormSource.rabbinicGezeirah, ⟨3, 3⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨3, 4⟩ (⟨NormSource.rabbinicGezeirah, ⟨3, 3⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.strictEntrenchment ⟨4, 4⟩ (⟨NormSource.rabbinicGezeirah, ⟨3, 3⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Rosh Hashanah 29b:5] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): התקין רבן יוחנן בן זכאי שיהו תוקעין -/
theorem takkanah_lapsed_reason_raavad_vs_rambam : actionLawful RepealReading.raavadTosafot ⟨3, 3⟩ (⟨NormSource.rabbinicTakkanah, ⟨3, 3⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ⟨3, 3⟩ (⟨NormSource.rabbinicTakkanah, ⟨3, 3⟩, true, true, false, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨3, 3⟩ (⟨NormSource.rabbinicTakkanah, ⟨3, 3⟩, true, true, false, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_29b

namespace Daf_30b
open Talmud.Semantics.Authority

/-- [Rosh Hashanah 30b:8] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): משחרב בית המקדש, התקין רבן יוחנן בן זכאי שיהו מקבלין עדות החדש כל היום -/
theorem rychanan_reversal_reason_lapsed : actionLawful RepealReading.raavadTosafot ⟨5, 71⟩ ({ source := .rabbinicTakkanah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨5, 71⟩ ({ source := .rabbinicTakkanah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Rosh Hashanah 30b:8] (machloket, kernel=Authority, app_votes=2/3, stmt_votes=1/3): משחרב בית המקדש, התקין רבן יוחנן בן זכאי שיהו מקבלין עדות החדש כל היום -/
theorem strict_entrenchment_blocks_repeal_but_not_bypass : actionLawful RepealReading.strictEntrenchment ⟨5, 71⟩ ({ source := .rabbinicTakkanah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ⟨5, 71⟩ ({ source := .rabbinicTakkanah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := false, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

/-- [Rosh Hashanah 30b:2] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): והלא מן התורה הוא אסור -/
theorem torah_prohibition_no_permanent_repeal : actionLawful RepealReading.rambam ⟨9, 100⟩ ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ⟨9, 100⟩ ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.strictEntrenchment ⟨9, 100⟩ ({ source := .torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_30b

namespace Daf_31b
open Talmud.Semantics.Authority

/-- [Rosh Hashanah 31b:7] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כבר נמנה עליה רבן יוחנן וביטלה, מפני התקלה -/
theorem rh31b_repeal_when_public_cannot_endure : ∀ (r : RepealReading) (c : CourtRank), actionLawful r c ({ source := NormSource.rabbinicGezeirah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := false, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by intro r c; cases r <;> rfl

/-- [Rosh Hashanah 31b:12] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כבר נמנו חבריך עליו והתירוהו -/
theorem rh31b_larger_court_repeal_readings : actionLawful RepealReading.rambam ⟨2, 2⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment ⟨2, 2⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_31b

end Talmud.Semantics.Corpus.RoshHashanah
