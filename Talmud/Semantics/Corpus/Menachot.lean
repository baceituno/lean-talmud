import Talmud.Semantics.Deontic
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Menachot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 35 | Verified theorems: 94 -/

namespace Talmud.Semantics.Corpus.Menachot

namespace Daf_3a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 3a:4] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): קדשי קדשים ששחטן בצפון -/
theorem menachot_3a_kodshei_kodashim_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Menachot 3a:5] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): שחיטתן בכל מקום בעזרה -/
theorem menachot_3a_kodashim_kalim_north_and_south_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Menachot 3a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחט להו בדרום -/
theorem menachot_3a_kodshei_kodashim_south_pasul_unlike_kalim : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

end Daf_3a

namespace Daf_5b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 5b:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ומה בעל מום שמותרת להדיוט – אסורה לגבוה -/
theorem baal_mum_pasul_for_altar : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 5b:5] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שאין מחשבה מועלת אלא במי שראוי לעבודה -/
theorem intent_requires_fit_offering : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 5b:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ובמקום הראוי לעבודה – לאפוקי נפגם המזבח -/
theorem intent_requires_fit_place : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_5b

namespace Daf_8b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 8b:12] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה עולה טעונה צפון -/
theorem kodshei_kodashim_require_north : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Menachot 8b:17] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שלמים ששחטן בהיכל -/
theorem kodashim_kalim_valid_in_courtyard_not_outside : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 8b:17] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ושחטו פתח אהל מועד -/
theorem outside_temple_invalid_for_both_classes : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_8b

namespace Daf_11b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 11b:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פסול, ואין בו כרת -/
theorem menachot_11b_wrong_place_intent_pasul_no_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 11b:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לאכול שיריה למחר -/
theorem menachot_11b_wrong_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 11b:13] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): להקטיר קומצה בחוץ -/
theorem menachot_11b_place_vs_time_intent_differ : ∀ c : KorbanClass, evaluateKorban { korbanClass := c, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ evaluateKorban { korbanClass := c, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } := by intro c; cases c <;> decide +kernel

end Daf_11b

namespace Daf_12a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 12a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חוץ לזמנו – פיגול וחייבין עליו כרת -/
theorem menachot_12a_time_intent_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 12a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ למקומו – פסול ואין בו כרת -/
theorem menachot_12a_place_intent_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 12a:7] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זה וזה פסול ואין בו כרת -/
theorem menachot_12a_both_intents_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_12a

namespace Daf_12b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 12b:18] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פסול ואין בו כרת -/
theorem mixed_place_and_time_intent_is_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 12b:1] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פיגול וחייבין עליו כרת -/
theorem pure_wrong_time_intent_is_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_12b

namespace Daf_13a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 13a:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הקומץ את המנחה לאכול שיריה או להקטיר קומצה למחר -/
theorem menachot_13a_kometz_next_day_intent_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 13a:7] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי יוסי אומר: פסול ואין בו כרת, וחכמים אומרים: פיגול וחייבין עליו כרת -/
theorem menachot_13a_pigul_karet_distinct_from_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ KorbanVerdict.pigulKaret ≠ KorbanVerdict.invalidPasul := by decide +kernel

end Daf_13a

namespace Daf_13b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 13b:15] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): וחכמים אומרים: זה וזה פיגול וחייבין עליו כרת -/
theorem menachot_13b_rabbis_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 13b:2] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): רבי יוסי אומר: פסול ואין בו כרת -/
theorem menachot_13b_yose_pasul_no_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 13b:17] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אילו איטמי חד אבר מי איטמי ליה כוליה -/
theorem menachot_13b_tumah_not_total : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel ≠ TumahLevel.aviAvot ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_13b

namespace Daf_14a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 14a:11] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): פיגל, שמחשבה בחוץ בדבר הנעשה בחוץ -/
theorem menachot_14a_pigul_outside_intent_on_outside_act : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 14a:10] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): לא פיגל, שמחשבה בחוץ בדבר הנעשה בפנים -/
theorem menachot_14a_wrong_place_intent_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

end Daf_14a

namespace Daf_14b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 14b:11] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): פיגול וחייבין עליה כרת -/
theorem chachamim_wrong_time_intent_is_pigul_karet : Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodashimKalim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 14b:11] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי יוסי אומר: פסול ואין בו כרת -/
theorem yose_pasul_differs_from_pigul_karet : Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodashimKalim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = Talmud.Semantics.TempleAndPurity.KorbanVerdict.invalidPasul ∧ Talmud.Semantics.TempleAndPurity.evaluateKorban { korbanClass := Talmud.Semantics.TempleAndPurity.KorbanClass.kodashimKalim, location := Talmud.Semantics.TempleAndPurity.SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ Talmud.Semantics.TempleAndPurity.KorbanVerdict.pigulKaret := by decide +kernel

end Daf_14b

namespace Daf_15a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 15a:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחט את התודה לאכול ממנה למחר -/
theorem todah_wrong_time_intent_pigul : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 15a:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הלחם מפוגל והתודה אינה מפוגלת -/
theorem todah_not_pigul_without_own_intent : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = KorbanVerdict.valid ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 15a:8] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): השוחט את הכבשים לאכול מהן למחר -/
theorem lambs_wrong_time_intent_pigul_both_locations : evaluateKorban ⟨.kodashimKalim, .northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_15a

namespace Daf_16b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 16b:14] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי מאיר אומר: פגול וחייבין עליו כרת -/
theorem meir_pigul_karet_wrong_time_intent : evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 16b:23] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חד אמר: פיגול, וחד אמר: פסול, וחד אמר: כשר -/
theorem three_verdicts_pigul_pasul_valid : evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, false, true⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, false, false⟩ = KorbanVerdict.valid ∧ KorbanVerdict.pigulKaret ≠ KorbanVerdict.invalidPasul ∧ KorbanVerdict.invalidPasul ≠ KorbanVerdict.valid := by decide +kernel

/-- [Menachot 16b:29] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ומאן דאמר פסול דברי הכל -/
theorem wrong_place_or_blemish_overrides_pigul : evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.northOfAltar, false, true, true⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.northOfAltar, true, true, false⟩ = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_16b

namespace Daf_17a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 17a:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ למקומו – פסול ואין בו כרת -/
theorem menachot_17a_chuts_limkomo_pasul_chuts_lizmano_pigul : (∀ k : KorbanClass, evaluateKorban ⟨k, .northOfAltar, false, false, true⟩ = .invalidPasul) ∧ (∀ k : KorbanClass, evaluateKorban ⟨k, .northOfAltar, false, true, false⟩ = .pigulKaret) := by constructor <;> (intro k; cases k <;> decide)

/-- [Menachot 17a:8] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחט אחד מן הכבשים לאכול ממנו למחר – הוא פיגול וחבירו כשר -/
theorem menachot_17a_one_lamb_pigul_companion_valid : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid := by decide +kernel

end Daf_17a

namespace Daf_17b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 17b:4] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כרת נמי ליחייב -/
theorem menachot_17b_time_intent_yields_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 17b:9] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אידי ואידי פסול ואין בו כרת -/
theorem menachot_17b_wrong_place_pasul_no_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.pigulKaret := by decide +kernel

end Daf_17b

namespace Daf_23b
open Talmud.Semantics.Kashrut

/-- [Menachot 23b:3] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל מין במינו לרבי יהודה לא בטיל -/
theorem rYehudah_min_bemino_not_nullified : mixturePermitted BitulShitta.rYehudah (⟨1000, 1, true, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

/-- [Menachot 23b:14] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): הא מין במינו בטיל -/
theorem chachamim_vs_rYehudah_same_species : mixturePermitted BitulShitta.chachamim (⟨60, 1, true, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted BitulShitta.rYehudah (⟨60, 1, true, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

/-- [Menachot 23b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): מין במינו לא בטל -/
theorem rYehudah_different_species_needs_sixty : mixturePermitted BitulShitta.rYehudah (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted BitulShitta.rYehudah (⟨59, 1, false, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

end Daf_23b

namespace Daf_24b
open Talmud.Semantics.Deontic

/-- [Menachot 24b:7] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): התם בבת אחת, הכא בזה אחר זה -/
theorem menachot_24b_simultaneous_vs_sequential : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Menachot 24b:4] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דהויא טומאה חמורה על טומאה קלה -/
theorem menachot_24b_heavier_on_lighter_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.rabbinic Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.rabbinic Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Menachot 24b:5] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דאידי ואידי טומאה קלה -/
theorem menachot_24b_same_level_plain_no_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.rabbinic Severity.rabbinic LayerMechanism.plain = false := by decide +kernel

end Daf_24b

namespace Daf_25a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 25a:2] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אם תאמר עון פיגול -/
theorem menachot_25a_pigul_wrong_time_intent : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 25a:1] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): יצא והקריבו – אין הציץ מרצה -/
theorem menachot_25a_yotzei_outside_invalid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 25a:9] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואימא עון בעל מום -/
theorem menachot_25a_blemish_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_25a

namespace Daf_26b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 26b:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בין חוץ למקומו בין חוץ לזמנו – פסול, ואין בו כרת -/
theorem menachot_26b_both_intents_pasul_not_pigul : ∀ k : KorbanClass, ∀ l : SlaughterLocation, ∀ b : Bool, evaluateKorban ⟨k, l, b, true, true⟩ = KorbanVerdict.invalidPasul ∧ evaluateKorban ⟨k, l, b, true, true⟩ ≠ KorbanVerdict.pigulKaret := by intro k l b; cases k <;> cases l <;> cases b <;> decide

/-- [Menachot 26b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חישב עליה חוץ למקומו – פסול, ואין בו כרת -/
theorem menachot_26b_wrong_place_intent_pasul : ∀ k : KorbanClass, ∀ l : SlaughterLocation, ∀ b : Bool, evaluateKorban ⟨k, l, b, false, true⟩ = KorbanVerdict.invalidPasul := by intro k l b; cases k <;> cases l <;> cases b <;> decide

/-- [Menachot 26b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem menachot_26b_wrong_time_intent_pigul : evaluateKorban ⟨KorbanClass.kodashimKalim, SlaughterLocation.otherCourtyard, false, true, false⟩ = KorbanVerdict.pigulKaret ∧ evaluateKorban ⟨KorbanClass.kodsheiKodashim, SlaughterLocation.northOfAltar, false, true, false⟩ = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_26b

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

namespace Daf_42b
open Talmud.Semantics.BerachotAndTefillah

/-- [Menachot 42b:1] (memra, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): כל שישנו בקשירה ישנו בכתיבה, כל שאינו בקשירה אינו בכתיבה -/
theorem tefillin_binding_obligation_sex_split : dailyRitualObligation DailyRitual.tefillin true false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tefillin false false false false = ObligationGrade.torah := by decide +kernel

/-- [Menachot 42b:4] (machloket, kernel=BerachotAndTefillah, app_votes=2/3, stmt_votes=1/3): מר סבר חובת טלית הוא, ומר סבר חובת גברא הוא -/
theorem tzitzit_garment_and_person_conditions : dailyRitualObligation DailyRitual.tzitzit false false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tzitzit false false true false = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.tzitzit true false true false = ObligationGrade.exempt := by decide +kernel

end Daf_42b

namespace Daf_43a
open Talmud.Semantics.BerachotAndTefillah

/-- [Menachot 43a:15] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): הכל חייבין בציצית, כהנים, לוים וישראלים -/
theorem men_with_four_corner_garment_obligated_tzitzit : ∀ s o, dailyRitualObligation DailyRitual.tzitzit false s true o = ObligationGrade.torah := by intro s o; rfl

/-- [Menachot 43a:15] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): רבי שמעון פוטר בנשים -/
theorem rabbi_shimon_exempts_women_tzitzit : ∀ s o, dailyRitualObligation DailyRitual.tzitzit true s true o = ObligationGrade.exempt := by intro s o; rfl

/-- [Menachot 43a:15] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): וכל מצות עשה שהזמן גרמא נשים פטורות -/
theorem time_bound_women_exempt_tzitzit_tefillin_differs_from_men : dailyRitualObligation DailyRitual.tzitzit true true true true = dailyRitualObligation DailyRitual.tefillin true true true true ∧ dailyRitualObligation DailyRitual.tzitzit true true true true ≠ dailyRitualObligation DailyRitual.tzitzit false true true true := by decide +kernel

end Daf_43a

namespace Daf_43b
open Talmud.Semantics.BerachotAndTefillah

/-- [Menachot 43b:1] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): על ארבע כנפות כסותך -/
theorem tzitzit_four_not_three : dailyRitualObligation DailyRitual.tzitzit false false true true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.tzitzit false false false true = ObligationGrade.exempt := by decide +kernel

/-- [Menachot 43b:10] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): תפילין בראשיהן ותפילין בזרועותיהן וציצית בבגדיהן ומזוזה לפתחיהן -/
theorem israel_surrounded_by_mitzvot : dailyRitualObligation DailyRitual.tefillin false false true true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.tzitzit false false true true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.mezuzah false false true true = ObligationGrade.torah := by decide +kernel

/-- [Menachot 43b:7] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): מצות עשה שהזמן גרמא היא -/
theorem woman_exempt_time_bound_but_mezuzah_obligated : dailyRitualObligation DailyRitual.shema true false true true = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tefillin true false true true = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tzitzit true false true true = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.mezuzah true false true true = ObligationGrade.torah := by decide +kernel

end Daf_43b

namespace Daf_44a
open Talmud.Semantics.BerachotAndTefillah

/-- [Menachot 44a:12] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): טלית שאולה, כל שלשים יום פטורה מן הציצית -/
theorem borrowed_tallit_tzitzit_thirty_days : dailyRitualObligation DailyRitual.tzitzit false false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.tzitzit false false true false = ObligationGrade.torah := by decide +kernel

/-- [Menachot 44a:13] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=3/3): כל שלשים יום פטור מן המזוזה, מיכן ואילך חייב -/
theorem rented_dwelling_mezuzah_thirty_days : dailyRitualObligation DailyRitual.mezuzah false false false false = ObligationGrade.exempt ∧ dailyRitualObligation DailyRitual.mezuzah false false false true = ObligationGrade.torah := by decide +kernel

/-- [Menachot 44a:16] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): כל שאינו מניח תפילין עובר בשמונה עשה -/
theorem man_tefillin_torah_obligation : ∀ s c o : Bool, dailyRitualObligation DailyRitual.tefillin false s c o = ObligationGrade.torah := by decide +kernel

end Daf_44a

namespace Daf_49a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 49a:5] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ותני עלה: פיגולן פיגול -/
theorem menachot_49a_pigul_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 49a:7] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וקתני: פיגולן פיגול -/
theorem menachot_49a_wrong_place_intent_not_pigul : ∀ b : Bool, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := b, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_49a

namespace Daf_56b
open Talmud.Semantics.Deontic

/-- [Menachot 56b:2] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הכל מודים במחמץ אחר מחמץ שהוא חייב -/
theorem menachot_56b_all_agree_second_leavening : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by intro s; cases s <;> decide

/-- [Menachot 56b:3] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): להביא נותק אחר כורת, שהוא חייב -/
theorem menachot_56b_nasruk_after_karut : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by intro s; cases s <;> decide

/-- [Menachot 56b:4] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): לא נחלקו אלא במטיל מום בבעל מום -/
theorem menachot_56b_blemish_on_blemished_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_56b

namespace Daf_59b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 59b:15] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): חוץ למקומו – פסול, ואין בו כרת -/
theorem menachot_59b_wrong_place_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 59b:15] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem menachot_59b_wrong_time_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 59b:15] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem menachot_59b_place_time_intent_differ : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } := by decide +kernel

end Daf_59b

namespace Daf_64a
open Talmud.Semantics.Shabbat

/-- [Menachot 64a:18] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): חולה שאמדוהו לגרוגרת אחת -/
theorem menachot_64a_sick_person_fig_override : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Menachot 64a:7] (mishnah, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): אין מחללין עליו את השבת -/
theorem menachot_64a_desecrate_vs_not : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended true ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.standardIntended false := by decide +kernel

/-- [Menachot 64a:15] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): רבא אמר: חייב, ורבה אמר: פטור -/
theorem menachot_64a_rabba_rava_fish_and_child : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh ∧ ShabbatVerdict.torahLiable ≠ ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

end Daf_64a

namespace Daf_78b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 78b:20] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחטה חוץ לזמנה וחוץ למקומה – קדש הלחם -/
theorem menachot_78b_wrong_time_is_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 78b:24] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שחטה חוץ לזמנה וחוץ למקומה – קדש הלחם -/
theorem menachot_78b_wrong_place_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 78b:21] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): רבי אליעזר אומר: קדש, וחכמים אומרים: לא קדש -/
theorem menachot_78b_blemish_is_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_78b

namespace Daf_79a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 79a:6] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואל יוכיח חוץ לזמנו, שפסול שיש בו כרת -/
theorem menachot_79a_pigul_karet_vs_wrong_place : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 79a:2] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): על חוץ למקומו, שרבי אליעזר אומר: קדש, ורבי יהושע אומר: לא קדש -/
theorem menachot_79a_blemish_and_wrong_place_both_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 79a:3] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הואיל וחוץ לזמנו פסול, וחוץ למקומו פסול -/
theorem menachot_79a_both_intent_defects_not_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ KorbanVerdict.valid := by decide +kernel

end Daf_79a

namespace Daf_83a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 83a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה שלמים מפגלין ומתפגלין -/
theorem shelamim_wrong_time_is_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret := by decide +kernel

/-- [Menachot 83a:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מה שלמים מפגלין ומתפגלין -/
theorem shelamim_wrong_place_intent_overrides_pigul : evaluateKorban { korbanClass := .kodashimKalim, location := .otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = .invalidPasul := by decide +kernel

/-- [Menachot 83a:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אי זבחי שלמי ציבור -/
theorem kodshei_kodashim_pigul_only_in_north : ∀ loc : SlaughterLocation, evaluateKorban { korbanClass := .kodsheiKodashim, location := loc, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = .pigulKaret ↔ loc = .northOfAltar := by intro loc; cases loc <;> decide +kernel

end Daf_83a

namespace Daf_100a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 100a:5] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): אין חייבין עליהן משום פיגול, נותר, וטמא -/
theorem disqualified_not_pigul_blemish : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } ≠ KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 100a:6] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואין חייבין עליהן משום פיגול, נותר, וטמא -/
theorem pasul_location_vs_pigul_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_100a

namespace Daf_102a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 102a:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שנשחטה חוץ לזמנה -/
theorem menachot_102a_wrong_time_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Menachot 102a:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחוץ למקומה -/
theorem menachot_102a_wrong_place_pasul_not_pigul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_102a

namespace Daf_105b
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 105b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ואותו אשם טעון שחיטה בצפון -/
theorem asham_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Menachot 105b:2] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): ואותו אשם טעון שחיטה בצפון -/
theorem asham_other_courtyard_invalid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 105b:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אשם זה יהא שלמי נדבה -/
theorem shelamim_other_courtyard_valid_but_asham_not : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_105b

namespace Daf_109a
open Talmud.Semantics.TempleAndPurity

/-- [Menachot 109a:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): יקריבנה במקדש, ואם הקריבה בבית חוניו – לא יצא -/
theorem olah_at_bet_honyo_invalid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Menachot 109a:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הרי עלי עולה שאקריבנה בבית חוניו -/
theorem any_class_outside_temple_invalid : ∀ c : KorbanClass, evaluateKorban { korbanClass := c, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by intro c; cases c <;> decide +kernel

/-- [Menachot 109a:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): יקריבנה במקדש -/
theorem olah_in_temple_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

end Daf_109a

end Talmud.Semantics.Corpus.Menachot
