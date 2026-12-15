import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Meilah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 15 | Verified theorems: 43 -/

namespace Talmud.Semantics.Corpus.Meilah

namespace Daf_2a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 2a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשי קדשים ששחטן בדרום – מועלין בהן -/
theorem meilah_2a_kodshei_kodashim_south_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 2a:8] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): נהי דאינו ראוי לקדשי קדשים, אבל ראוי הוא לקדשים קלים -/
theorem meilah_2a_south_fit_for_kodashim_kalim_not_kodshei_kodashim : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 2a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ששחטן חוץ לזמנו וחוץ למקומו -/
theorem meilah_2a_both_wrong_time_and_place_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_2a

namespace Daf_2b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 2b:5] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): קדשי קדשים ששחטן בדרום -/
theorem meilah_2b_kodashim_south_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 2b:4] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ולעולם דשחטן וקבל דמן בצפון -/
theorem meilah_2b_kodashim_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Meilah 2b:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כיון דשחטן בדרום -/
theorem meilah_2b_south_slaughter_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_2b

namespace Daf_3b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 3b:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): זריקת פיגול אינו מוציא מידי מעילה בקדשי קדשים -/
theorem meilah_3b_pigul_kodshei_kodashim_north : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 3b:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואינו מביא לידי מעילה בקדשים קלים -/
theorem meilah_3b_pigul_kalim_vs_kodshei_other_courtyard : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 3b:10] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שחטה חוץ לזמנה וחוץ למקומה -/
theorem meilah_3b_both_intents_wrong_place_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 4a:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הריני שוחט סימן ראשון חוץ לזמנו, וסימן שני חוץ למקומו -/
theorem mixed_time_and_place_intent_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 4a:2] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): איסורא דמייתי לידי פיגול -/
theorem wrong_time_intent_alone_yields_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 4a:10] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אלא: לעולם דזריק, וכי תניא ההיא, בעולה -/
theorem olah_wrong_time_intent_north_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_4a

namespace Daf_4b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 4b:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שנשחטה חוץ לזמנה, וחוץ למקומה -/
theorem meilah_4b_wrong_time_pigul_wrong_place_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 4b:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): וחוץ למקומה -/
theorem meilah_4b_wrong_place_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 4b:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הפיגול בקדשי קדשים – מועלין בו -/
theorem meilah_4b_pigul_kodshei_kodashim_vs_kalim : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_4b

namespace Daf_5a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 5a:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שנשחטה חוץ לזמנה, וחוץ למקומה -/
theorem meilah_5a_wrong_time_intent_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 5a:13] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שנשחטה חוץ למקומה, חוץ לזמנה -/
theorem meilah_5a_wrong_place_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 5a:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): וחוץ למקומה, ושקבלו פסולין -/
theorem meilah_5a_outside_temple_pasul_both_classes : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 5b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אלא חוץ לזמנו וחוץ למקומו -/
theorem meilah_5b_chuts_lizmano_vs_limkomo : evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.otherCourtyard, false, true, false⟩ = KorbanVerdict.pigulKaret ∧ evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.otherCourtyard, false, false, true⟩ = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 5b:11] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הפיגול – לעולם מועלין בו -/
theorem meilah_5b_pigul_not_valid : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, false⟩ ≠ KorbanVerdict.valid := by decide +kernel

/-- [Meilah 5b:10] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאר פסולין דלא איתנון בציבור -/
theorem meilah_5b_other_pasul_not_pigul : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, true, true, false⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.otherCourtyard, false, true, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_5b

namespace Daf_7b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 7b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חייב משום פיגול, נותר, וטמא -/
theorem meilah_7b_kodshei_kodashim_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 7b:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חייבין עליו משום פיגול -/
theorem meilah_7b_kodashim_kalim_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_7b

namespace Daf_8a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 8a:4] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חייבין עליו משום פיגול -/
theorem bird_chatat_pigul_karet : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by decide +kernel

/-- [Meilah 8a:4] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חייבין עליו משום פיגול -/
theorem pigul_needs_valid_location : evaluateKorban { korbanClass := .kodsheiKodashim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

end Daf_8a

namespace Daf_8b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 8b:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מטמא את הקדש, ופוסל את התרומה -/
theorem meir_sheni_affects_kodesh_and_terumah : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood = Talmud.Semantics.TempleAndPurity.TumahLevel.shlishi ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.terumahFood = Talmud.Semantics.TempleAndPurity.TumahLevel.shlishi := by decide +kernel

/-- [Meilah 8b:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כשם שהוא פוסל משקה תרומה ואוכלי תרומה, כך הוא פוסל משקה קדש ואוכלי קדש -/
theorem chachamim_kodesh_parallels_terumah : (∀ s ∈ [Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot, Talmud.Semantics.TempleAndPurity.TumahLevel.av, Talmud.Semantics.TempleAndPurity.TumahLevel.rishon, Talmud.Semantics.TempleAndPurity.TumahLevel.sheni], Talmud.Semantics.TempleAndPurity.transmitTumah s Talmud.Semantics.TempleAndPurity.PurityTarget.terumahFood = Talmud.Semantics.TempleAndPurity.transmitTumah s Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood) ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Meilah 8b:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לרבי מאיר כאוכל שני -/
theorem sheni_differs_from_rishon_on_kodesh_and_chullin : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood ≠ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni := by decide +kernel

/-- [Meilah 8b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שוינהו רבנן לטבול יום כראשון -/
theorem rabbanan_rishon_degrades_one_grade : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.terumahFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

end Daf_8b

namespace Daf_9a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 9a:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חוץ למקומן – פסול ואין בו כרת -/
theorem meilah_9a_wrong_place_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 9a:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חוץ לזמנן – פיגול וחייבין עליו כרת -/
theorem meilah_9a_wrong_time_is_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 9a:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול ואין בו כרת -/
theorem meilah_9a_wrong_place_never_pigul : ∀ (k : KorbanClass) (l : SlaughterLocation) (b t : Bool), evaluateKorban { korbanClass := k, location := l, hasBlemish := b, wrongTimeIntentChutsLizmano := t, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by intro k l b t; cases k <;> cases l <;> cases b <;> cases t <;> decide

end Daf_9a

namespace Daf_15a
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 15a:7] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשי קדשים ששחטן בדרום -/
theorem kodshei_kodashim_south_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Meilah 15a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לחייב עליהם משום פיגול ונותר וטמא -/
theorem kalim_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Meilah 15a:3] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לחייב עליהן משום פיגול נותר וטמא -/
theorem pigul_requires_no_wrong_place_intent : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_15a

namespace Daf_16a
open Talmud.Semantics.Deontic

/-- [Meilah 16a:7] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): האי תנא סבר איסור חל על איסור -/
theorem meilah_16a_issur_chal_al_issur_kolel : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahDouble Talmud.Semantics.Deontic.LayerMechanism.kolel = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahDouble Talmud.Semantics.Deontic.LayerMechanism.kolel = false := by decide +kernel

/-- [Meilah 16a:4] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אבר מן החי נוהג בטמאה -/
theorem meilah_16a_ever_min_hachai_mosif : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rYosi Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.mosif = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.mosif = false := by decide +kernel

end Daf_16a

namespace Daf_17b
open Talmud.Semantics.TempleAndPurity

/-- [Meilah 17b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מצטרפין זה עם זה לטמא בקל שבשניהם -/
theorem meilah_17b_combine_at_lighter_grade : transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.av PurityTarget.chullinFood ≠ transmitTumah TumahLevel.rishon PurityTarget.chullinFood := by decide +kernel

/-- [Meilah 17b:12] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ומי קא עביד שני ראשון -/
theorem meilah_17b_sheni_cannot_make_rishon : transmitTumah TumahLevel.sheni PurityTarget.personOrVessel ≠ TumahLevel.rishon ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood ≠ TumahLevel.rishon ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood ≠ TumahLevel.rishon ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood ≠ TumahLevel.rishon := by decide +kernel

/-- [Meilah 17b:13] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): בני חדא ביקתא אינון -/
theorem meilah_17b_rishon_sheni_same_for_shlishi : transmitTumah TumahLevel.rishon PurityTarget.terumahFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood ≠ TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

end Daf_17b

namespace Daf_22a
open Talmud.Semantics.Status

/-- [Meilah 22a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ומיחל ושותה מיד, דברי רבי מאיר -/
theorem meir_yesh_bereirah_works_at_both_levels : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true := by decide +kernel

/-- [Meilah 22a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרים -/
theorem others_forbid_bereirah_dispute : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

/-- [Meilah 22a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרים -/
theorem never_bereirah_blocks_every_level : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

end Daf_22a

end Talmud.Semantics.Corpus.Meilah
