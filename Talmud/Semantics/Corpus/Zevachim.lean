import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Kashrut
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Zevachim.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 72 | Verified theorems: 208 -/

namespace Talmud.Semantics.Corpus.Zevachim

namespace Daf_3a
open Talmud.Semantics.Status

/-- [Zevachim 3a:6] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): דילמא שאני התם, דאין ברירה -/
theorem ein_bereirah_fails_torah_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Zevachim 3a:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולאיזה שארצה אגרש -/
theorem torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s; cases s <;> decide

/-- [Zevachim 3a:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולאיזה שארצה אגרש -/
theorem ein_bereirah_true_implies_rabbinic : ∀ l : LawLevel, bereirahValid BereirahShitta.einBereirah l = true → l = LawLevel.rabbinic := by intro l; cases l <;> decide

end Daf_3a

namespace Daf_4a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 4a:10] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שכן טעונות צפון -/
theorem zev_4a_kodshei_kodashim_require_north : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 4a:10] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שכן טעונות צפון -/
theorem zev_4a_kalim_not_requiring_north_differs : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } ≠ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } := by decide +kernel

end Daf_4a

namespace Daf_13b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 13b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כלום למדנו פיגול – אלא משלמים -/
theorem shelamim_wrong_time_intent_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 13b:11] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הואיל וחוץ למקומו פוסל בשלמים -/
theorem shelamim_chutz_limkomo_removes_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 13b:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דבר הפוסל בהן מוציאם מידי פיגול -/
theorem wrong_place_intent_never_pigul : ∀ c : KorbanCase, c.wrongPlaceIntentChutsLimkomo = true → evaluateKorban c ≠ KorbanVerdict.pigulKaret := by intro c h; cases c with | mk k l b t p => cases k <;> cases l <;> cases b <;> cases t <;> cases p <;> simp_all [evaluateKorban]

end Daf_13b

namespace Daf_14a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 14a:10] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה לחוץ לזמנו, שכן כרת -/
theorem zev14a_chutz_lizmano_karet : evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by decide +kernel

/-- [Zevachim 14a:8] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו, שפוסל בשלמים -/
theorem zev14a_wrong_time_pigul_both_classes : evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by decide +kernel

/-- [Zevachim 14a:13] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זה חוץ למקומו -/
theorem zev14a_chutz_limkomo_pasul_not_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = .invalidPasul := by decide +kernel

end Daf_14a

namespace Daf_23b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 23b:1] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אם עון פיגול – הרי כבר נאמר -/
theorem zev23b_pigul_distinct_from_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 23b:3] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אלא טומאת מת -/
theorem zev23b_corpse_tumah_chain_person : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Zevachim 23b:5] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לעולם בשרץ -/
theorem zev23b_sheretz_defiles_kodesh : transmitTumah TumahLevel.av PurityTarget.kodeshFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.kodeshFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

end Daf_23b

namespace Daf_25b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 25b:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הצורם אזן הפר, ואחר כך קיבל דמו – פסול -/
theorem zev25b_blemished_kodshei_kodashim_pasul : ∀ c : KorbanCase, c.korbanClass = KorbanClass.kodsheiKodashim → c.hasBlemish = true → evaluateKorban c = KorbanVerdict.invalidPasul := by intro c _ h; simp [evaluateKorban, h]

/-- [Zevachim 25b:15] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שיהא תמים ובן שנה בשעת שחיטה -/
theorem zev25b_kodashim_kalim_tamim_required : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

end Daf_25b

namespace Daf_26a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 26a:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): קדשי קדשים – שחיטתן בצפון -/
theorem kodshei_kodashim_slaughter_north_only : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodsheiKodashim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 26a:10] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשים קלים – שחיטתן בפנים -/
theorem kodashim_kalim_slaughter_inside_courtyard : evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 26a:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בעל מום קא מקריב -/
theorem blemished_korban_always_pasul : ∀ (c : KorbanClass) (l : SlaughterLocation), evaluateKorban ⟨c, l, true, false, false⟩ = .invalidPasul := by intro c l; cases c <;> cases l <;> decide

end Daf_26a

namespace Daf_26b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 26b:7] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): משום דפסיל במחשבה -/
theorem zev26b_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 26b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): לפיכך הן פוסלין במחשבה -/
theorem zev26b_wrong_place_intent_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 26b:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וכולן שקיבלו חוץ לזמנו וחוץ למקומו -/
theorem zev26b_both_intents_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_26b

namespace Daf_27a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 27a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ למקומו – פסול, ואין בו כרת -/
theorem zev27a_chutz_limkomo_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 27a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem zev27a_chutz_lizmano_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 27a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חזר וחישב בין חוץ לזמנו בין חוץ למקומו – פסול, ואין בו כרת -/
theorem zev27a_both_intents_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

end Daf_27a

namespace Daf_27b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 27b:14] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פסול, ואין בו כרת -/
theorem zev27b_wrong_place_intent_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 27b:15] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פיגול, וחייבין עליו כרת -/
theorem zev27b_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 27b:14] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לאכול בשרו בחוץ -/
theorem zev27b_wrong_place_overrides_time : ∀ b : Bool, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := b, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_27b

namespace Daf_28a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 28a:11] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem zev28a_place_pasul_time_pigul : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, true⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, false⟩ = .pigulKaret := by decide +kernel

/-- [Zevachim 28a:15] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול ואין בו כרת -/
theorem zev28a_wrong_place_never_pigul : ∀ c : KorbanCase, c.wrongPlaceIntentChutsLimkomo = true → evaluateKorban c ≠ .pigulKaret := by intro c h; rcases c with ⟨k, l, b, t, p⟩; simp at h; subst h; cases k <;> cases l <;> cases b <;> cases t <;> decide

/-- [Zevachim 28a:14] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואיבעית אימא, תני -/
theorem zev28a_time_intent_pigul_both_classes : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, false⟩ = .pigulKaret := by decide +kernel

end Daf_28a

namespace Daf_28b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 28b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): למעוטי חוץ למקומו מכרת -/
theorem chutz_limkomo_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 28b:12] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זה חוץ לזמנו -/
theorem chutz_lizmano_is_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 28b:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ולמעוטי נותר מכרת -/
theorem wrong_time_and_wrong_place_differ : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } := by decide +kernel

end Daf_28b

namespace Daf_29a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 29a:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): זה חוץ לזמנו -/
theorem zev29a_pigul_is_chuts_lizmano : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 29a:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זה חוץ למקומו -/
theorem zev29a_wrong_place_intent_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 29a:12] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): במחשבה הוא נפסל -/
theorem zev29a_intent_disqualifies_valid_korban : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.valid := by decide +kernel

end Daf_29a

namespace Daf_29b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 29b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ למקומו – פסול, ואין בו כרת -/
theorem zev29b_place_intent_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 29b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – פגול, וחייבין עליו כרת -/
theorem zev29b_time_intent_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 29b:15] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחכמים אומרים: זה וזה – פסול, ואין בו כרת -/
theorem zev29b_sages_place_intent_overrides_time : ∀ t : Bool, evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := t, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_29b

namespace Daf_30a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 30a:2] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אם מחשבת הזמן קדמה למחשבת המקום – פיגול, וחייבין עליו כרת -/
theorem time_intent_only_is_pigul_karet : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = .pigulKaret := by decide +kernel

/-- [Zevachim 30a:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): סימן שני חוץ למקומו -/
theorem place_intent_only_is_pasul : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, true⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 30a:15] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): פיגול, וחייבין עליו כרת -/
theorem time_only_pigul_but_place_only_pasul : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, true⟩ = .invalidPasul := by decide +kernel

end Daf_30a

namespace Daf_31a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 31a:5] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): נפל זה בעצמו וזה בעצמו על ככר של תרומה -/
theorem separate_fall_makes_terumah_shlishi : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Zevachim 31a:5] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): נפלו שניהן כאחת -/
theorem joint_fall_makes_terumah_sheni : transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood ≠ transmitTumah TumahLevel.sheni PurityTarget.terumahFood := by decide +kernel

/-- [Zevachim 31a:12] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חישב שיאכלוהו כלבים למחר -/
theorem wrong_time_intent_is_pigul_but_place_intent_overrides : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_31a

namespace Daf_31b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 31b:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כחצי זית בחוץ כחצי זית למחר – פסול -/
theorem zev_31b_place_and_time_intent_pasul : evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = .invalidPasul := by decide +kernel

/-- [Zevachim 31b:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הא כחצי זית למחר – פיגול -/
theorem zev_31b_time_intent_only_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by decide +kernel

/-- [Zevachim 31b:14] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואפילו בקדשי קדשים -/
theorem zev_31b_time_intent_pigul_all_classes : ∀ k : KorbanClass, evaluateKorban { korbanClass := k, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by intro k; cases k <;> decide +kernel

end Daf_31b

namespace Daf_32b
open Talmud.Semantics.Deontic

/-- [Zevachim 32b:5] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מוטב יבוא עשה שיש בו כרת, וידחה עשה שאין בו כרת -/
theorem karet_aseh_overrides_simple_and_blocked_if_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 32b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): טבול יום אל יכנס למחנה לויה -/
theorem yochanan_rabbinic_restriction_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 32b:7] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אידי ואידי עשה שיש בו כרת הוא -/
theorem karet_level_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true := by decide +kernel

end Daf_32b

namespace Daf_34b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 34b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו וחוץ למקומו -/
theorem zev34b_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 34b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הואיל ומרצה לפיגולו -/
theorem zev34b_wrong_place_intent_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 34b:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול – מהו שיעשה שירים -/
theorem zev34b_blemished_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_34b

namespace Daf_35a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 35a:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): השוחט את הזבח לאכול דבר שאין דרכו לאכול -/
theorem zev_35a_unusual_intent_kasher : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 35a:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואין חייבין עליהן משום פיגול ונותר וטמא -/
theorem zev_35a_wrong_place_never_pigul : ∀ (c : KorbanClass) (l : SlaughterLocation) (t : Bool), evaluateKorban ({ korbanClass := c, location := l, hasBlemish := false, wrongTimeIntentChutsLizmano := t, wrongPlaceIntentChutsLimkomo := true } : KorbanCase) ≠ KorbanVerdict.pigulKaret := by intro c l t; cases c <;> cases l <;> cases t <;> decide

/-- [Zevachim 35a:16] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פיגל בזבח – נתפגל השליל -/
theorem zev_35a_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_35a

namespace Daf_35b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 35b:1] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): נתפגלו אימורין עצמן -/
theorem zev35b_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 35b:21] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי יהודה פוסל וחכמים מכשירין -/
theorem zev35b_yehuda_wrong_place_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 35b:14] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי עקיבא מכשיר בבעלי מומים -/
theorem zev35b_blemish_blocks_pigul_default : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 36a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאין מחשבה פוסלת אלא בחוץ לזמנו וחוץ למקומו -/
theorem other_intents_do_not_disqualify : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid := by decide +kernel

/-- [Zevachim 36a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בחוץ לזמנו וחוץ למקומו -/
theorem time_intent_pigul_place_intent_pasul : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, true⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, true⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 36a:15] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חטאת ששחטה בדרום וחטאת שנכנס דמה לפנים, פסולה -/
theorem chatat_slaughtered_south_pasul : evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 36b:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואי אתה מחייבו על חטאת ששחטה בדרום -/
theorem chatat_south_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 36b:6] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חזר וחישב חוץ למקומו – פסול, ואין בו כרת -/
theorem wrong_place_pasul_wrong_time_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 36b:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חזר וחישב בין חוץ לזמנו בין חוץ למקומו – פסול, ואין בו כרת -/
theorem both_intents_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_36b

namespace Daf_41b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 41b:13] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מאי שלא כתיקנה – חוץ למקומו -/
theorem rava_wrong_place_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 41b:5] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פיגול, וחייבין עליו כרת -/
theorem wrong_time_intent_is_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 41b:8] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול ואין בו כרת -/
theorem wrong_place_intent_blocks_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

end Daf_41b

namespace Daf_42a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 42a:1] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): רבי מאיר אומר: פיגול, וחייבין עליו כרת -/
theorem zev42a_meir_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 42a:3] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כגון שפיגל בשחיטה, דחד מתיר הוא -/
theorem zev42a_pigul_at_slaughter_any_class : ∀ c : KorbanClass, evaluateKorban { korbanClass := c, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by intro c; cases c <;> rfl

end Daf_42a

namespace Daf_42b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 42b:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): רבי מאיר אומר: פיגול, וחייבין עליו כרת -/
theorem meir_pigul_karet_valid_korban : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 42b:3] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כיון דחשיב ביה בפנים פסולה -/
theorem wrong_place_intent_blocks_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 42b:12] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואלו דברים שאין חייבין עליהם משום פיגול -/
theorem outside_temple_no_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_42b

namespace Daf_43a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 43a:7] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הלן, והיוצא, והטמא, ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem zev43a_chuts_lizmano_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 43a:7] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הלן, והיוצא, והטמא, ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem zev43a_chuts_limkomo_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_43a

namespace Daf_43b
open Talmud.Semantics.MetaRules

/-- [Zevachim 43b:14] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין -/
theorem dayo_caps_chachamim : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 43b:14] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין -/
theorem dayo_tarfon_vs_chachamim : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full ∧ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 43b:14] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין -/
theorem dayo_chachamim_strict_always : ∀ b u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim b u = b := by intro b u; rfl

end Daf_43b

namespace Daf_44b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 44b:13] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פיגל, שמחשבה בחוץ בדבר הנעשה בחוץ -/
theorem outside_thought_outside_act_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 44b:12] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שמחשבה בחוץ בדבר הנעשה בפנים לא פיגל -/
theorem no_operative_intent_not_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 44b:11] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פיגל בדבר הנעשה בחוץ – פיגל -/
theorem kodshei_kodashim_north_pigul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_44b

namespace Daf_47a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 47a:12] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): קדשי קדשים – שחיטתן בצפון -/
theorem kodshei_kodashim_north_valid_other_pasul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 47a:12] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): קדשי קדשים – שחיטתן בצפון -/
theorem kodshei_kodashim_non_north_always_pasul : ∀ loc : SlaughterLocation, loc ≠ SlaughterLocation.northOfAltar → evaluateKorban { korbanClass := .kodsheiKodashim, location := loc, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by intro loc h; cases loc <;> first | exact absurd rfl h | rfl

/-- [Zevachim 47a:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שמעתי שהבעלים מפגלין -/
theorem wrong_time_intent_in_north_is_pigul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_47a

namespace Daf_47b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 47b:3] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בצפון -/
theorem asham_slaughtered_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 47b:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בצפון -/
theorem asham_slaughtered_elsewhere_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 47b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בצפון -/
theorem kodshei_kodashim_valid_iff_north : ∀ loc : SlaughterLocation, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := loc, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ↔ loc = SlaughterLocation.northOfAltar := by intro loc; cases loc <;> decide +kernel

end Daf_47b

namespace Daf_48a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 48a:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחט אתו על ירך המזבח צפנה -/
theorem olah_north_valid : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid := by decide +kernel

/-- [Zevachim 48a:20] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחט את החטאת במקום העולה -/
theorem chatat_other_courtyard_invalid : evaluateKorban { korbanClass := .kodsheiKodashim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

/-- [Zevachim 48a:23] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אף זה בצפון -/
theorem chatat_north_required_for_validity : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

end Daf_48a

namespace Daf_48b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 48b:1] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שאם לא שחטה בצפון פסול -/
theorem chatat_not_north_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 48b:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שיהו טעונות צפון -/
theorem chatat_requires_north_only : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 48b:17] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ואין פסח בצפון -/
theorem pesach_no_north_requirement : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

end Daf_48b

namespace Daf_49a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 49a:8] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אשם מנלן דבעי צפון -/
theorem asham_requires_north : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 49a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): במקומה תהא -/
theorem kodshei_kodashim_not_valid_outside_north : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 49a:6] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסח בשאר ימות השנה -/
theorem pesach_as_shelamim_kodashim_kalim : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_49a

namespace Daf_52b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 52b:18] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שחיטתן בצפון -/
theorem chatat_tzibur_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 52b:18] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בצפון -/
theorem chatat_tzibur_not_north_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_52b

namespace Daf_53b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 53b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): העולה קדשי קדשים, שחיטתה בצפון -/
theorem olah_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 53b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): העולה קדשי קדשים, שחיטתה בצפון -/
theorem olah_not_north_pasul : ∀ w p : Bool, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := w, wrongPlaceIntentChutsLimkomo := p } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 53b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): עולה מאי טעמא תני ליה קדשי קדשים -/
theorem kodshei_kodashim_vs_kalim_other_courtyard : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_53b

namespace Daf_54b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 54b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): שחיטתן בצפון וקיבול דמן בכלי שרת בצפון -/
theorem kodshei_kodashim_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 54b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שחיטתן בצפון וקיבול דמן בכלי שרת בצפון -/
theorem kodshei_kodashim_other_courtyard_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 54b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שחיטתן בצפון וקיבול דמן בכלי שרת בצפון -/
theorem north_requirement_distinguishes_kodashim_kalim : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_54b

namespace Daf_55a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 55a:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה עולה בצפון, אף זבחי שלמי צבור בצפון -/
theorem shelamei_tzibur_north_only : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 55a:19] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): קדשים קלים, שהוכשרו בכל הרוחות -/
theorem kodashim_kalim_all_directions : evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 55a:19] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אינו דין שהוכשרו בצפון -/
theorem kal_vachomer_north_kodashim_kalim : [SlaughterLocation.northOfAltar, SlaughterLocation.otherCourtyard, SlaughterLocation.outsideTemple].all (fun l => !(evaluateKorban ⟨.kodsheiKodashim, l, false, false, false⟩ == .valid) || (evaluateKorban ⟨.kodashimKalim, l, false, false, false⟩ == .valid)) = true := by decide +kernel

end Daf_55a

namespace Daf_55b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 55b:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחד להכשיר צפון, וחד להכשיר צדדין -/
theorem kalim_north_and_sides_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 55b:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): כדי להכשיר את העזרה כולה לאכילת קדשי קדשים, ולשחיטת קדשים קלים -/
theorem kodshei_kodashim_sides_invalid_but_kalim_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 55b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחטו פתח אהל מועד -/
theorem shelamim_outside_temple_invalid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_55b

namespace Daf_56a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 56a:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ושוחטין שם קדשים קלים -/
theorem kalim_slaughter_in_courtyard_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 56a:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ואין שוחטין שם קדשים קלים -/
theorem kalim_slaughter_outside_invalid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_56a

namespace Daf_56b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 56b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בכל מקום בעזרה -/
theorem kalim_other_courtyard_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 56b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטתן בכל מקום בעזרה -/
theorem kalim_anywhere_in_courtyard_valid : ∀ l : SlaughterLocation, (l = SlaughterLocation.northOfAltar ∨ l = SlaughterLocation.otherCourtyard) → evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := l, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by intro l h; rcases h with rfl | rfl <;> decide +kernel

/-- [Zevachim 56b:10] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשים קלים – שחיטתן בכל מקום בעזרה -/
theorem kalim_limited_to_courtyard_kodshei_kodashim_north_only : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_56b

namespace Daf_58a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 58a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): רבי יוסי אומר: כאילו נשחטו בצפון -/
theorem yose_top_of_altar_as_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 58a:1] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מחצי המזבח ולדרום -/
theorem yose_bar_yehuda_south_half_kodshei_kodashim_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 58a:8] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אבל שלמים, דלא דחיק ליה מקום -/
theorem shelamim_south_valid_unlike_kodshei_kodashim : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_58a

namespace Daf_63a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 63a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): מה עולה טעונה צפון, אף מנחה טעונה צפון -/
theorem zev63a_kodshei_kodashim_require_north : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 63a:14] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ולא יהא טפל חמור מן העיקר -/
theorem zev63a_kodashim_kalim_not_stricter_location : evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 63a:7] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הואיל ועולה קדשי קדשים -/
theorem zev63a_olah_vs_shelamim_courtyard_differs : evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ ≠ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ := by decide +kernel

end Daf_63a

namespace Daf_63b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 63b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה חטאת טעונה צפון -/
theorem chatat_requires_north : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, false, false⟩ = KorbanVerdict.valid ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.otherCourtyard, false, false, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 63b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אף מנחה טעונה צפון -/
theorem north_requirement_overrides_pigul_intent : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.outsideTemple, false, false, false⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.otherCourtyard, false, true, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_63b

namespace Daf_64b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 64b:17] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem zev64b_time_intent_pigul : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 64b:17] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול ואין בו כרת -/
theorem zev64b_place_intent_pasul_no_karet : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, false, true⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, false, true⟩ ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 64b:19] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מלק חוץ למקומו, מיצה הדם חוץ לזמנו -/
theorem zev64b_matir_not_as_required_not_pigul : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, true⟩ = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_64b

namespace Daf_65a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 65a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פסול, ואין בו כרת -/
theorem zev_65a_mixed_intents_pasul_no_karet : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 65a:3] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אם מחשבת הזמן קדמה למחשבת המקום – פיגול, וחייבין עליו כרת -/
theorem zev_65a_time_only_pigul_place_only_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 65a:3] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זה וזה פסול ואין בו כרת -/
theorem zev_65a_chachamim_place_intent_always_pasul : ∀ b : Bool, evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := b, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by intro b; cases b <;> rfl

end Daf_65a

namespace Daf_67a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 67a:1] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשי קדשים ששחטן בדרום -/
theorem kodshei_kodashim_south_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 67a:2] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחטן לשם קדשים קלים -/
theorem kodashim_kalim_south_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 67a:3] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): אשם ששחטו בצפון -/
theorem asham_north_valid_location : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 67a:5] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אשם ששחטו בדרום לשם שלמים -/
theorem asham_south_pasul_not_pigul : ∀ b : Bool, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := b, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_67a

namespace Daf_69b
open Talmud.Semantics.MetaRules

/-- [Zevachim 69b:4] (mishnah, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיה כנבלת בהמה -/
theorem yosi_dayo_caps_at_half : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 69b:2] (mishnah, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): אמר רבי מאיר: קל וחומר -/
theorem meir_kal_vachomer_uncapped : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Zevachim 69b:5] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): ורבי מאיר לא דריש -/
theorem meir_yosi_dayo_machloket : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

/-- [Zevachim 69b:6] (beraita, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): אלא דיו לבא מן הדין להיות כנדון -/
theorem dayo_strict_ignores_uncapped : ∀ u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half u = PenaltyTier.half := by intro u; rfl

end Daf_69b

namespace Daf_70a
open Talmud.Semantics.Deontic

/-- [Zevachim 70a:8] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא איסור נבילה ויחול על איסור חלב -/
theorem zev70a_neveilah_chal_al_chelev : prohibitionTakesEffect .chachamim .torahKaret .torahSimple .mosif = true ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .kolel = true := by decide +kernel

/-- [Zevachim 70a:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואי אשמעינן טריפה -/
theorem zev70a_plain_fails_but_batachat_holds : prohibitionTakesEffect .chachamim .torahKaret .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .batAchat = true := by decide +kernel

/-- [Zevachim 70a:8] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא איסור טריפה ויחול על איסור חלב -/
theorem zev70a_shitta_contrast_layering : prohibitionTakesEffect .rShimon .torahKaret .torahSimple .mosif = false ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .mosif = true := by decide +kernel

end Daf_70a

namespace Daf_73a
open Talmud.Semantics.MetaRules

/-- [Zevachim 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): כל דפריש – מרובא פריש -/
theorem zev73a_rov_when_not_fixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Zevachim 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש – מרובא פריש -/
theorem zev73a_nonfixed_follows_majority : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Zevachim 73a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הוה ליה קבוע -/
theorem zev73a_kavua_blocks_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

end Daf_73a

namespace Daf_73b
open Talmud.Semantics.MetaRules

/-- [Zevachim 73b:1] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): וכל קבוע כמחצה על מחצה דמי -/
theorem kavua_never_permitted_by_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Zevachim 73b:1] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): מרובא פריש -/
theorem rov_permits_when_not_kavua : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Zevachim 73b:1] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כמחצה על מחצה דמי -/
theorem kavua_blocks_rov_distinction : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } ≠ permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := true } := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.MetaRules

/-- [Zevachim 74a:8] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ששים למקום אחד – אוסרות -/
theorem zevachim_74a_fixed_place_never_permitted : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Zevachim 74a:8] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): איסורא ברובא איתיה -/
theorem zevachim_74a_rov_not_karov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

/-- [Zevachim 74a:10] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ספק עבודה זרה אסורה, וספק ספיקה מותרת -/
theorem zevachim_74a_sfek_sfeika_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.MetaRules

/-- [Zevachim 74b:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הותרו כולן -/
theorem reish_lakish_rov_permits : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true := by decide +kernel

/-- [Zevachim 74b:9] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): ושאר אסורין עד שיפתחו -/
theorem fixed_source_stays_forbidden : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by decide +kernel

/-- [Zevachim 74b:3] (terutz, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הך דנפל – דאיסורא נפל -/
theorem rov_beats_karov_in_mixture : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

end Daf_74b

namespace Daf_75b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 75b:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי שמעון אומר: שניהם ישחטו בצפון -/
theorem zevachim_75b_both_valid_in_north : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, false, false⟩ = .valid := by decide +kernel

/-- [Zevachim 75b:14] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אמרו לו: אין מביאין קדשים לבית הפסול -/
theorem zevachim_75b_other_courtyard_pasul_for_asham_only : evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid := by decide +kernel

end Daf_75b

namespace Daf_77b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 77b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אלא טעמיה דרבי אליעזר -/
theorem blemished_kodashim_kalim_invalid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 77b:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הא עבר מום -/
theorem blemish_gone_unblemished_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 77b:5] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בשר בעלת מום -/
theorem blemish_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_77b

namespace Daf_79a
open Talmud.Semantics.Kashrut

/-- [Zevachim 79a:1] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): אין דם מבטל דם, אין רוק מבטל רוק -/
theorem zev79a_same_species_not_nullified_rYehudah : mixturePermitted BitulShitta.rYehudah ⟨100, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Zevachim 79a:1] (machloket, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): רבי יהודה אומר משום רבן גמליאל -/
theorem zev79a_same_species_rYehudah_vs_chachamim : mixturePermitted BitulShitta.rYehudah ⟨100, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨100, 1, true, false, false, false, false⟩ = true := by decide +kernel

/-- [Zevachim 79a:4] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): מין בשאינו מינו – בטעמא -/
theorem zev79a_different_species_sixty_threshold : mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

end Daf_79a

namespace Daf_82b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 82b:3] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חוץ לזמנו, ״פגול״ – חוץ למקומו -/
theorem zev82b_time_intent_pigul_place_intent_pasul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 82b:3] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חוץ לזמנו, ״פגול״ – חוץ למקומו -/
theorem zev82b_place_intent_overrides_time_intent : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } := by decide +kernel

/-- [Zevachim 82b:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כיון שיצא בשר חוץ למחיצתו, נאסר -/
theorem zev82b_outside_temple_invalid_for_all_classes : ∀ cls : KorbanClass, evaluateKorban { korbanClass := cls, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by intro cls; cases cls <;> decide +kernel

end Daf_82b

namespace Daf_84a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 84a:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ושנשחט חוץ לזמנו וחוץ למקומו -/
theorem zev84a_time_vs_place_intent : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 84a:8] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הרובע, והנרבע, והמוקצה, והנעבד, והאתנן, והמחיר, והכלאים, והטרפה, והיוצא דופן, ובעלי מומין -/
theorem zev84a_blemished_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 84a:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הלן, והיוצא, והטמא -/
theorem zev84a_outside_temple_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_84a

namespace Daf_84b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 84b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – הואיל ומרצה לפיגולו -/
theorem chuts_lizmano_is_pigul : evaluateKorban ({ korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 84b:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ למקומו – הואיל ואיתקש לחוץ לזמנו -/
theorem chuts_limkomo_pasul_not_pigul : evaluateKorban ({ korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } : KorbanCase) = KorbanVerdict.invalidPasul ∧ evaluateKorban ({ korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } : KorbanCase) ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 84b:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): יוצא – שהיוצא כשר בבמה -/
theorem yotze_outside_temple_pasul : ∀ cls : KorbanClass, evaluateKorban ({ korbanClass := cls, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.invalidPasul := by intro cls; cases cls <;> rfl

end Daf_84b

namespace Daf_92a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 92a:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שנשחטה חוץ לזמנה וחוץ למקומה -/
theorem chatat_wrong_time_pigul_wrong_place_pasul : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, true⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 92a:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחוץ למקומה, ושקיבלו -/
theorem chatat_wrong_place_overrides_wrong_time : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, true⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodsheiKodashim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 92a:12] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחיטת צפון, וקבלת כלי -/
theorem chatat_north_only_vs_kalim_anywhere : evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid := by decide +kernel

end Daf_92a

namespace Daf_92b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 92b:9] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שכן בהמה, שחיטת צפון, וקבלת כלי -/
theorem chatat_behema_north_slaughter_required : Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.valid ∧ Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 92b:13] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וליטעמיך, גבי קדשי קדשים דקתני -/
theorem kodshei_kodashim_vs_kalim_other_courtyard : Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.valid ∧ Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 92b:2] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שכן חוץ כמותה, ואכילה כמותה -/
theorem outside_temple_invalid_both_classes : Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodsheiKodashim, .outsideTemple, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul ∧ Talmud.Semantics.TempleAndPurity.evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul := by decide +kernel

end Daf_92b

namespace Daf_97b
open Talmud.Semantics.Deontic

/-- [Zevachim 97b:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): וניתי עשה ולידחי את לא תעשה -/
theorem zev97b_kushya_aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Zevachim 97b:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואין עשה דוחה את לא תעשה ועשה -/
theorem zev97b_ravashi_no_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahDouble := by decide +kernel

end Daf_97b

namespace Daf_98a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 98a:5] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מה שלמים מפגלין ומתפגלין -/
theorem shelamim_pigul_north : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 98a:5] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): אף כל מפגלין ומתפגלין -/
theorem kodashim_kalim_pigul_other_courtyard : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 98a:5] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אף כל מפגלין ומתפגלין -/
theorem pigul_requires_valid_place_kodshei_kodashim : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_98a

namespace Daf_99b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 99b:2] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אין כלי מטמא כלי -/
theorem zev99b_vessel_does_not_defile_vessel : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon := by decide +kernel

/-- [Zevachim 99b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): האוכל שלישי של תרומה -/
theorem zev99b_terumah_sheni_yields_shlishi : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni := by decide +kernel

/-- [Zevachim 99b:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אלמא באכילה עבוד רבנן מעלה -/
theorem zev99b_shlishi_terumah_vs_kodesh : transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

end Daf_99b

namespace Daf_103a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 103a:19] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פרט לשנשחטה חוץ לזמנה וחוץ למקומה -/
theorem olah_chuts_lizmano_not_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 103a:19] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שלא יהו הכהנים זכאין בעורה -/
theorem olah_chuts_limkomo_pasul_even_with_time_intent : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 103a:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): עורות קדשים קלים לבעלים, עורות קדשי קדשים לכהנים -/
theorem kodshei_kodashim_vs_kalim_other_courtyard : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

end Daf_103a

namespace Daf_105b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 105b:9] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כל היכא דמטמא אדם במגע – מונין בו ראשון ושני -/
theorem counts_rishon_sheni_when_person_defiled : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni := by decide +kernel

/-- [Zevachim 105b:12] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אין מטמא אדם – אין מונין בו ראשון ושני -/
theorem person_not_defiled_by_rishon_but_chullin_is : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood ≠ Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Zevachim 105b:12] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כל היכא דמטמא אדם – מונין בו ראשון ושני -/
theorem chullin_chain_from_aviavot_reaches_sheni_then_stops : Talmud.Semantics.TempleAndPurity.transmitTumah (Talmud.Semantics.TempleAndPurity.transmitTumah (Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood) Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood) Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

end Daf_105b

namespace Daf_106a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 106a:10] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחט בחוץ והעלה בחוץ – פטור, שלא העלה אלא דבר פסול -/
theorem outside_slaughter_is_pasul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

/-- [Zevachim 106a:10] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי יוסי הגלילי אומר: שחט בפנים והעלה בחוץ -/
theorem inside_slaughter_valid_unlike_outside : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

/-- [Zevachim 106a:11] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אף טמא שאכל את הטהור, כיון שנגע בו – טמאוהו -/
theorem impure_touch_makes_kodesh_impure : transmitTumah .av .kodeshFood = .rishon ∧ transmitTumah .aviAvot .kodeshFood = .av ∧ transmitTumah .rishon .kodeshFood = .sheni := by decide +kernel

end Daf_106a

namespace Daf_107b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 107b:13] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ראוי לשחיטת קדשים קלים -/
theorem kalim_south_valid : evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.otherCourtyard, false, false, false⟩ = KorbanVerdict.valid := by decide +kernel

/-- [Zevachim 107b:13] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאף על פי שאין ראוי לשחיטת קדשי קדשים -/
theorem kodashim_south_invalid : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.otherCourtyard, false, false, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 107b:13] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאין ראוי לשחיטת קדשים ולשחיטת כל זבח -/
theorem outside_invalid_for_both_classes : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.outsideTemple, false, false, false⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.outsideTemple, false, false, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_107b

namespace Daf_108a
open Talmud.Semantics.Deontic

/-- [Zevachim 108a:12] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): שכן טומאת הגוף בכרת -/
theorem zev_108a_body_impurity_karet_outranks_flesh : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 108a:14] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דרבנן סברי אמרינן מיגו -/
theorem zev_108a_migo_dispute_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Zevachim 108a:15] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): תיתי טומאת הגוף דחמירא, ותחול על טומאת בשר -/
theorem zev_108a_yosi_mosif_objection : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

end Daf_108a

namespace Daf_109a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 109a:6] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שנשחט חוץ לזמנו וחוץ למקומו -/
theorem zev109a_time_vs_place_intent : evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, false, true⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 109a:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שהיה פסולן בקודש והקריבן בחוץ -/
theorem zev109a_outside_temple_invalid : evaluateKorban ⟨.kodsheiKodashim, .outsideTemple, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Zevachim 109a:12] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): כאן בפיגול, כאן במחשבת פיגול -/
theorem zev109a_blemish_blocks_pigul : evaluateKorban ⟨.kodashimKalim, .northOfAltar, true, true, false⟩ ≠ .pigulKaret ∧ evaluateKorban ⟨.kodashimKalim, .northOfAltar, true, true, false⟩ = .invalidPasul := by decide +kernel

end Daf_109a

namespace Daf_119b
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 119b:14] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שחיטת צפון – דכתיב: ״צפונה לפני ה׳״ -/
theorem zevachim_119b_north_slaughter_kodshei_kodashim : evaluateKorban { korbanClass := .kodsheiKodashim, location := .northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid ∧ evaluateKorban { korbanClass := .kodsheiKodashim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .valid := by decide +kernel

/-- [Zevachim 119b:10] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): ושחט והעלה בשעת איסור הבמות בחוץ -/
theorem zevachim_119b_outside_temple_pasul : evaluateKorban { korbanClass := .kodsheiKodashim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul ∧ evaluateKorban { korbanClass := .kodashimKalim, location := .outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = .invalidPasul := by decide +kernel

end Daf_119b

namespace Daf_120a
open Talmud.Semantics.TempleAndPurity

/-- [Zevachim 120a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): קדשי קדשים ששחטן בדרום -/
theorem kodshei_kodashim_south_pasul : Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodsheiKodashim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul := by decide +kernel

/-- [Zevachim 120a:14] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דם מתיר ומפגל בגדולה וקטנה -/
theorem pigul_applies_both_classes : Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodashimKalim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.pigulKaret ∧ Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodsheiKodashim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.pigulKaret := by decide +kernel

/-- [Zevachim 120a:14] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מומין וזמן בגדולה וקטנה -/
theorem blemish_overrides_pigul : Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodashimKalim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul := by decide +kernel

end Daf_120a

end Talmud.Semantics.Corpus.Zevachim
