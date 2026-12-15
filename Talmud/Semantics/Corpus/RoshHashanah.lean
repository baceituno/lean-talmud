import Talmud.Semantics.Authority
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Rosh Hashanah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 8 | Verified theorems: 22 -/

namespace Talmud.Semantics.Corpus.RoshHashanah

namespace Daf_6b
open Talmud.Semantics.Mitzvot

/-- [Rosh Hashanah 6b:15] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הא לא מיחייבא בראיה -/
theorem woman_not_obligated_in_reiyah_model : mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } : ObligationSubject) = false := by decide +kernel

/-- [Rosh Hashanah 6b:15] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הא איתה בשמחה -/
theorem woman_obligated_in_simchah_model : mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } : ObligationSubject) = true := by decide +kernel

/-- [Rosh Hashanah 6b:16] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): ותיפוק ליה דהא איתה בשמחה -/
theorem woman_bal_teacher_negative_model : mitzvahObligates ({ polarity := MitzvahPolarity.negative, domain := MitzvahDomain.templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } : ObligationSubject) = true := by decide +kernel

end Daf_6b

namespace Daf_9b
open Talmud.Semantics.TempleAndPurity

/-- [Rosh Hashanah 9b:11] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שלש שנים ערלים -/
theorem rh9b_orlah_first_three_years : treeFruitStatus 1 = TreeFruitStatus.orlahForbiddenBenefit ∧ treeFruitStatus 2 = TreeFruitStatus.orlahForbiddenBenefit ∧ treeFruitStatus 3 = TreeFruitStatus.orlahForbiddenBenefit := by decide +kernel

/-- [Rosh Hashanah 9b:11] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ובשנה הרביעית -/
theorem rh9b_fourth_year_neta_revai : treeFruitStatus 4 = TreeFruitStatus.netaRevaiRedeemable ∧ treeFruitStatus 3 ≠ treeFruitStatus 4 ∧ treeFruitStatus 5 = TreeFruitStatus.ordinaryPermitted := by decide +kernel

end Daf_9b

namespace Daf_14b
open Talmud.Semantics.TempleAndPurity

/-- [Rosh Hashanah 14b:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): לערלה ולרבעי ולשביעית -/
theorem etrog_like_tree_orlah_revai : treeFruitStatus 3 = TreeFruitStatus.orlahForbiddenBenefit ∧ treeFruitStatus 4 = TreeFruitStatus.netaRevaiRedeemable := by decide +kernel

/-- [Rosh Hashanah 14b:11] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): היתה שלישית נכנסת לרביעית -/
theorem third_year_entering_fourth_changes_status : treeFruitStatus 3 ≠ treeFruitStatus 4 ∧ (∀ y : Nat, y < 4 → treeFruitStatus y = TreeFruitStatus.orlahForbiddenBenefit) := by decide +kernel

/-- [Rosh Hashanah 14b:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אתרוג שוה לאילן לכל דבר -/
theorem etrog_as_tree_fifth_year_permitted : treeFruitStatus 5 = TreeFruitStatus.ordinaryPermitted ∧ treeFruitStatus 4 ≠ treeFruitStatus 5 := by decide +kernel

end Daf_14b

namespace Daf_15a
open Talmud.Semantics.TempleAndPurity

/-- [Rosh Hashanah 15a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פטורה מן המעשר ופטורה מן הביעור -/
theorem rabbah_shemittah_etrog_exempt_maaser : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := true } = false := by decide +kernel

/-- [Rosh Hashanah 15a:8] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אי הכי תיחייב במעשר -/
theorem abaye_chanata_etrog_would_be_obligated : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true := by decide +kernel

/-- [Rosh Hashanah 15a:11] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אין לך דבר שחייב במעשר אלא אם כן גדל בחיוב ונלקט בחיוב -/
theorem shemittah_produce_never_obligated_maaser : ∀ p : ProduceCase, p.isShemittahProduce = true → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

end Daf_15a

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

namespace Daf_33a
open Talmud.Semantics.Mitzvot

/-- [Rosh Hashanah 33a:5] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אין מעכבין לא את הנשים ולא את התינוקות מלתקוע ביום טוב -/
theorem shofar_woman_not_obligated : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Rosh Hashanah 33a:5] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אין מעכבין את התינוקות מלתקוע -/
theorem shofar_minor_not_obligated : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Rosh Hashanah 33a:1] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): לא תעשה — סכינא -/
theorem negative_binds_man_and_woman : mitzvahObligates { polarity := .negative, domain := .shabbatAndMoed, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := .negative, domain := .shabbatAndMoed, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true := by decide +kernel

end Daf_33a

end Talmud.Semantics.Corpus.RoshHashanah
