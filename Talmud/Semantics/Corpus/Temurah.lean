import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Temurah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 6 | Verified theorems: 16 -/

namespace Talmud.Semantics.Corpus.Temurah

namespace Daf_3b
open Talmud.Semantics.Mitzvot

/-- [Temurah 3b:3] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אם אינו ענין לשבועת שוא — תניהו ענין לשבועת שקר, דלוקה -/
theorem oath_negative_lashes_obligates_adult_not_minor : mitzvahObligates (⟨.negative, .ethicsAndSpeech, false, false, false, false, false, .lashes⟩ : MitzvahSpec) (⟨true, false, false, false, false⟩ : ObligationSubject) = true ∧ mitzvahObligates (⟨.negative, .ethicsAndSpeech, false, false, false, false, false, .lashes⟩ : MitzvahSpec) (⟨false, false, false, false, false⟩ : ObligationSubject) = false ∧ PenaltyGrade.lashes.rank = 1 := by decide +kernel

/-- [Temurah 3b:2] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): בית דין של מעלה הוא דאין מנקין אותו, אבל בית דין של מטה מלקין ומנקין אותו -/
theorem lashes_is_earthly_penalty_below_heavenly : PenaltyGrade.lashes ≠ PenaltyGrade.none ∧ PenaltyGrade.lashes.rank < PenaltyGrade.deathByHeaven.rank ∧ PenaltyGrade.lashes.rank < PenaltyGrade.karet.rank := by decide +kernel

/-- [Temurah 3b:15] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אמר קרא ״אם לא תשמר״, וכתיב ״והפלא ה׳ את מכותך״ -/
theorem curse_in_name_lashes_binds_woman : mitzvahObligates (⟨.negative, .ethicsAndSpeech, false, false, false, false, false, .lashes⟩ : MitzvahSpec) (⟨true, true, false, false, false⟩ : ObligationSubject) = true ∧ PenaltyGrade.lashes.rank = 1 := by decide +kernel

end Daf_3b

namespace Daf_4b
open Talmud.Semantics.Deontic

/-- [Temurah 4b:7] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אם ישראל הוא מחזיר ואינו לוקה -/
theorem temurah_4b_ones_israel_aseh_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Temurah 4b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ולא אתי חד עשה ועקר תרי לאוי -/
theorem temurah_4b_one_aseh_not_uproot_two_lavs : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Temurah 4b:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כהנים — טעמא אחרינא הוא -/
theorem temurah_4b_kohen_distinct_from_israel : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } ≠ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } := by decide +kernel

end Daf_4b

namespace Daf_8a
open Talmud.Semantics.TempleAndPurity

/-- [Temurah 8a:2] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מי חזי להקרבה -/
theorem blemished_not_fit_for_offering : ∀ c : KorbanCase, c.hasBlemish = true → evaluateKorban c = KorbanVerdict.invalidPasul := by intro c h; unfold evaluateKorban; simp [h]

/-- [Temurah 8a:2] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אלא לאו בתם, וקתני נמכר הוא -/
theorem tam_kodashim_kalim_valid_in_courtyard : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Temurah 8a:1] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): ואת דמם תזרוק על המזבח -/
theorem outside_temple_slaughter_invalid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_8a

namespace Daf_15b
open Talmud.Semantics.Authority

/-- [Temurah 15b:9] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הוראת שעה היתה -/
theorem temurah_15b_hora_at_shaah_torah_emergency_not_repeal : ∀ r : RepealReading, actionLawful r (⟨1,1⟩ : CourtRank) (⟨NormSource.torah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.emergencySuspension = true ∧ actionLawful r (⟨1,1⟩ : CourtRank) (⟨NormSource.torah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by intro r; cases r <;> decide +kernel

/-- [Temurah 15b:19] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין מגדלין בהמה דקה בארץ ישראל -/
theorem temurah_15b_gezeirah_entrenched_repeal_readings : actionLawful RepealReading.rambam (⟨1,1⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam (⟨6,6⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment (⟨6,6⟩ : CourtRank) (⟨NormSource.rabbinicGezeirah, ⟨5,5⟩, true, true, true, false⟩ : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

end Daf_15b

namespace Daf_24a
open Talmud.Semantics.TempleAndPurity

/-- [Temurah 24a:6] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): המפריש חטאת, והרי היא בעלת מום — מוכרה, ומביא אחרת תחתיה -/
theorem blemished_chatat_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Temurah 24a:19] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): תמימה תקרב, בעלת מום תפדה -/
theorem unblemished_chatat_valid_blemished_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_24a

namespace Daf_33b
open Talmud.Semantics.TempleAndPurity

/-- [Temurah 33b:17] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כל הקדשים שנשחטו חוץ לזמנן וחוץ למקומן -/
theorem temurah_33b_wrong_time_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Temurah 33b:17] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כל הקדשים שנשחטו חוץ לזמנן וחוץ למקומן -/
theorem temurah_33b_wrong_place_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.valid := by decide +kernel

/-- [Temurah 33b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כל הקדשים שנפל בהן מום, ושחטן -/
theorem temurah_33b_blemished_never_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_33b

end Talmud.Semantics.Corpus.Temurah
