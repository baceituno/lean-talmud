import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity
import Talmud.Semantics.EthicsAndNoahide

/-! Layer 2 consensus-verified halakhic theorems for Tractate Yoma.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 23 | Verified theorems: 67 -/

namespace Talmud.Semantics.Corpus.Yoma

namespace Daf_2a
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 2a:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחטאת טעונה צפונה -/
theorem chatat_north_valid : evaluateKorban ({ korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.valid := by decide +kernel

/-- [Yoma 2a:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחטאת טעונה צפונה -/
theorem chatat_not_north_always_pasul : ∀ b w p : Bool, evaluateKorban ({ korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := b, wrongTimeIntentChutsLizmano := w, wrongPlaceIntentChutsLimkomo := p } : KorbanCase) = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Yoma 2a:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחטאת טעונה צפונה -/
theorem chatat_north_requirement_contrast_kalim : evaluateKorban ({ korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.valid ∧ evaluateKorban ({ korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } : KorbanCase) = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_2a

namespace Daf_6a
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 6a:14] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): בועל נדה כטמא מת -/
theorem yoma_6a_boel_niddah_like_tamei_met : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah (transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel) PurityTarget.personOrVessel = TumahLevel.rishon := by decide +kernel

/-- [Yoma 6a:14] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): בעל קרי כמגע שרץ -/
theorem yoma_6a_baal_keri_like_sheretz_toucher : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_6a

namespace Daf_10a
open Talmud.Semantics.BerachotAndTefillah

/-- [Yoma 10a:13] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): חוץ מלשכת פרהדרין, שהיה בה בית דירה לכהן גדול -/
theorem parhedrin_dwelling_mezuzah : dailyRitualObligation DailyRitual.mezuzah false false false true = ObligationGrade.torah ∧ dailyRitualObligation DailyRitual.mezuzah false false false false = ObligationGrade.exempt := by decide +kernel

/-- [Yoma 10a:14] (kushya, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): והלא כמה לשכות היו במקדש שהיה להן בית דירה -/
theorem dwelling_chamber_not_exempt_in_kernel : dailyRitualObligation DailyRitual.mezuzah false false false true ≠ ObligationGrade.exempt := by decide +kernel

/-- [Yoma 10a:16] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): רבי יהודה מחייב בעירוב ובמזוזה ובמעשר -/
theorem mezuzah_dwelling_independent_of_other_flags : ∀ w s f : Bool, dailyRitualObligation DailyRitual.mezuzah w s f true = ObligationGrade.torah := by decide +kernel

end Daf_10a

namespace Daf_10b
open Talmud.Semantics.BerachotAndTefillah

/-- [Yoma 10b:5] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): סוכה דירת קבע בעינן, ומיחייבא במזוזה -/
theorem yehuda_sukkah_permanent_dwelling_mezuzah_torah : dailyRitualObligation DailyRitual.mezuzah false false false true = ObligationGrade.torah := by decide +kernel

/-- [Yoma 10b:5] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): סוכה דירת עראי בעינן, ולא מיחייבא במזוזה -/
theorem rabbanan_sukkah_temporary_dwelling_mezuzah_exempt : dailyRitualObligation DailyRitual.mezuzah false false false false = ObligationGrade.exempt := by decide +kernel

/-- [Yoma 10b:6] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): דירה בעל כרחה שמה דירה -/
theorem lishkah_dwelling_status_changes_mezuzah_obligation : dailyRitualObligation DailyRitual.mezuzah false false false true ≠ dailyRitualObligation DailyRitual.mezuzah false false false false := by decide +kernel

end Daf_10b

namespace Daf_11a
open Talmud.Semantics.BerachotAndTefillah

/-- [Yoma 11a:9] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ביתך המיוחד לך -/
theorem mezuzah_dwelling_obligated_regardless : ∀ w s g : Bool, dailyRitualObligation DailyRitual.mezuzah w s g true = ObligationGrade.torah := by decide +kernel

/-- [Yoma 11a:9] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): פרט לבית התבן ולבית הבקר ולבית העצים ולבית האוצרות -/
theorem mezuzah_nondwelling_exempt : ∀ w s g : Bool, dailyRitualObligation DailyRitual.mezuzah w s g false = ObligationGrade.exempt := by decide +kernel

/-- [Yoma 11a:4] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): בית הכנסת שיש בו בית דירה לחזן הכנסת חייבת במזוזה -/
theorem mezuzah_dwelling_unlike_shema_for_women : dailyRitualObligation DailyRitual.mezuzah true true true true ≠ dailyRitualObligation DailyRitual.shema true true true true := by decide +kernel

end Daf_11a

namespace Daf_13a
open Talmud.Semantics.Status

/-- [Yoma 13a:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): ודילמא לא מייתא -/
theorem yoma13a_get_void_if_condition_unmet : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Yoma 13a:8] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי לא מיתה — מיגרשא לה -/
theorem yoma13a_get_takes_effect_if_condition_met : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ true = true := by decide +kernel

/-- [Yoma 13a:9] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולא חדא מינייהו -/
theorem yoma13a_undoubled_condition_dispute : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

end Daf_13a

namespace Daf_13b
open Talmud.Semantics.Status

/-- [Yoma 13b:1] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שתמות חברתיך -/
theorem yoma_13b_get_on_condition_death_of_rival : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Yoma 13b:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שאכנס אני לבית הכנסת -/
theorem yoma_13b_complementary_conditions_one_get_stands : ∀ a : Bool, (conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) a || conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) (!a)) = true ∧ (conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) a && conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) (!a)) = false := by decide +kernel

end Daf_13b

namespace Daf_36a
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 36a:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): איזהו צפון — מקיר של מזבח צפוני ועד כותל העזרה -/
theorem kodshei_kodashim_north_only : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Yoma 36a:4] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): נוקמיה בכולה עזרה -/
theorem kodashim_kalim_anywhere_in_courtyard_unlike_kodshei : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodsheiKodashim, .otherCourtyard, false, false, false⟩ ≠ .valid := by decide +kernel

/-- [Yoma 36a:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הכל מודים שפסול -/
theorem outside_temple_invalid_for_both_classes : evaluateKorban ⟨.kodsheiKodashim, .outsideTemple, false, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .outsideTemple, false, false, false⟩ = .invalidPasul := by decide +kernel

end Daf_36a

namespace Daf_55b
open Talmud.Semantics.Status

/-- [Yoma 55b:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה לית ליה ברירה -/
theorem yoma55b_no_bereirah_torah_level : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Yoma 55b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה לית ליה ברירה -/
theorem yoma55b_bereirah_dispute_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

/-- [Yoma 55b:6] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הלוקח יין מבין הכותיים -/
theorem yoma55b_rabbinic_bereirah_split : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_55b

namespace Daf_56b
open Talmud.Semantics.Status

/-- [Yoma 56b:1] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אלמא אין ברירה -/
theorem ein_bereirah_torah_fails_rabbinic_works : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Yoma 56b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואמר להם: לכשיבקע -/
theorem meir_yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Yoma 56b:6] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): למזרח ומערב נמי אין ברירה -/
theorem never_bereirah_fails_rabbinic_unlike_ein : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_56b

namespace Daf_63a
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 63a:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): פסח ששחטו בחוץ בשאר ימות השנה -/
theorem pesach_outside_offseason_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Yoma 63a:15] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שלמים נינהו -/
theorem shelamim_inside_valid_outside_pasul : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Yoma 63a:13] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שהקריבו חטאתם ואשמם בחוץ -/
theorem kodshei_kodashim_not_valid_outside : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

end Daf_63a

namespace Daf_63b
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 63b:13] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואיצטריך למיכתב בעל מום -/
theorem blemish_disqualifies_but_unblemished_valid : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Yoma 63b:1] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואל פתח אהל מועד לא הביאו -/
theorem outside_temple_invalid_both_classes : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Yoma 63b:11] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ואשה לא תתנו מהם -/
theorem blemish_overrides_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := true, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

end Daf_63b

namespace Daf_64a
open Talmud.Semantics.TempleAndPurity

/-- [Yoma 64a:8] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מום בם — הוא דלא ירצו -/
theorem yoma_64a_blemish_pasul_until_passes : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, true, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, false, false⟩ = .valid := by decide +kernel

/-- [Yoma 64a:7] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): בעל מום עובר, לאו אף על גב דלא חזי השתא -/
theorem yoma_64a_passing_blemish_kalim : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, true, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid := by decide +kernel

end Daf_64a

namespace Daf_73b
open Talmud.Semantics.Deontic

/-- [Yoma 73b:17] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מודה ריש לקיש שאסור מדרבנן -/
theorem yoma_73b_half_shiur_rabbinic_tier : Severity.permitted.rank < Severity.rabbinic.rank ∧ Severity.rabbinic.rank < Severity.torahSimple.rank := by decide +kernel

/-- [Yoma 73b:19] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מושבע ועומד מהר סיני הוא -/
theorem yoma_73b_plain_oath_on_prohibited_fails : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true := by decide +kernel

/-- [Yoma 73b:18] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי שמעון פוטר -/
theorem yoma_73b_rshimon_vs_chachamim_kolel : prohibitionTakesEffect .rShimon .torahSimple .torahSimple .kolel = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true := by decide +kernel

/-- [Yoma 73b:20] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אי אתה מוצא אלא במפרש חצי שיעור -/
theorem yoma_73b_reish_lakish_half_shiur_oath_permitted_base : prohibitionTakesEffect .rShimon .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .chachamim .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .rYosi .permitted .torahSimple .plain = true := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.Deontic

/-- [Yoma 74a:7] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי יוחנן אמר: אסור מן התורה, ריש לקיש אמר: מותר מן התורה -/
theorem yoma_74a_half_shiur_dispute : Severity.rank Severity.torahSimple > Severity.rank Severity.permitted ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

/-- [Yoma 74a:5] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לא אמרו אלא בכחצי שיעור, אבל כשיעור — ענוש כרת -/
theorem yoma_74a_issur_below_karet : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Yoma 74a:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מדרבנן, וקרא — אסמכתא בעלמא -/
theorem yoma_74a_rabbinic_asmachta_tier : Severity.rank Severity.permitted < Severity.rank Severity.rabbinic ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.Moed

/-- [Yoma 74b:9] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): ענוי שהוא אבידת הנפש, ואי זה זה? זה אכילה ושתיה -/
theorem yk_eating_drinking_forbidden_without_pikuach : yomKippurAfflictionPermitted YomKippurAffliction.eatingOrDrinking false = false ∧ yomKippurAfflictionPermitted YomKippurAffliction.eatingOrDrinking true = true := by decide +kernel

/-- [Yoma 74b:2] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=3/3): וכל מלאכה לא תעשו -/
theorem yk_all_melacha_forbidden_both_shittot : ∀ (s : YomTovShitta) (a : YomTovAct), yomTovActPermitted s Festival.yomKippur a = false := by intro s a; rfl

/-- [Yoma 74b:2] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מה מלאכה שב ואל תעשה, אף ענוי נפש שב ואל תעשה -/
theorem yk_affliction_permitted_iff_pikuach : ∀ (a : YomKippurAffliction) (p : Bool), yomKippurAfflictionPermitted a p = p := by intro a p; cases p <;> rfl

end Daf_74b

namespace Daf_76b
open Talmud.Semantics.Moed

/-- [Yoma 76b:8] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): רחיצה וסיכה, מנא לן דאיקרי עינוי -/
theorem anointing_forbidden_without_pikuach_nefesh : yomKippurAfflictionPermitted YomKippurAffliction.anointing false = false := by decide +kernel

/-- [Yoma 76b:10] (terutz, kernel=Moed, app_votes=3/3, stmt_votes=1/3): אשכחן סיכה, רחיצה מנא לן -/
theorem washing_forbidden_without_pikuach_nefesh : yomKippurAfflictionPermitted YomKippurAffliction.washingForPleasure false = false := by decide +kernel

/-- [Yoma 76b:11] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מנין לסיכה שהיא כשתיה ביום הכפורים -/
theorem anointing_same_status_as_drinking : ∀ b : Bool, yomKippurAfflictionPermitted YomKippurAffliction.anointing b = yomKippurAfflictionPermitted YomKippurAffliction.eatingOrDrinking b := by decide +kernel

end Daf_76b

namespace Daf_77b
open Talmud.Semantics.Moed

/-- [Yoma 77b:4] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אסור לרחוץ מקצת גופו ככל גופו -/
theorem yoma_77b_washing_forbidden_without_pikuach : yomKippurAfflictionPermitted YomKippurAffliction.washingForPleasure false = false ∧ yomKippurAfflictionPermitted YomKippurAffliction.washingForPleasure true = true := by decide +kernel

/-- [Yoma 77b:4] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=1/3): אסור לסוך מקצת גופו ככל גופו -/
theorem yoma_77b_no_affliction_permitted_without_pikuach : ∀ a : YomKippurAffliction, yomKippurAfflictionPermitted a false = false := by intro a; cases a <;> rfl

/-- [Yoma 77b:1] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): ״אם תענה״ — מתשמיש -/
theorem yoma_77b_marital_relations_afflicted : yomKippurAfflictionPermitted YomKippurAffliction.maritalRelations false = false ∧ yomKippurAfflictionPermitted YomKippurAffliction.maritalRelations true = true := by decide +kernel

end Daf_77b

namespace Daf_78b
open Talmud.Semantics.Moed

/-- [Yoma 78b:11] (memra, kernel=Moed, app_votes=3/3, stmt_votes=2/3): אם מחמת סכנת עקרב — מותר -/
theorem yoma_78b_scorpion_danger_permits_shoes : yomKippurAfflictionPermitted YomKippurAffliction.leatherShoes true = true := by decide +kernel

/-- [Yoma 78b:5] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=2/3): תינוקות מותרין בכולן, חוץ מנעילת הסנדל -/
theorem yoma_78b_shoes_forbidden_without_danger : yomKippurAfflictionPermitted YomKippurAffliction.leatherShoes false = false := by decide +kernel

/-- [Yoma 78b:10] (beraita, kernel=Moed, app_votes=3/3, stmt_votes=1/3): החיה תנעול את הסנדל — משום צינה -/
theorem yoma_78b_danger_permits_every_affliction : ∀ a : YomKippurAffliction, yomKippurAfflictionPermitted a true = true := by intro a; simp [yomKippurAfflictionPermitted]

end Daf_78b

namespace Daf_82a
open Talmud.Semantics.EthicsAndNoahide

/-- [Yoma 82a:9] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): שאין לך דבר שעומד בפני פקוח נפש, חוץ מעבודה זרה וגילוי עריות ושפיכות דמים -/
theorem yoma_82a_three_cardinal_sins_always_martyrdom : ∀ ctx : CoercionContext, evaluatePikuachNefesh CoercedTransgression.idolatry ctx = PikuachNefeshVerdict.giveLifeMartyrdom ∧ evaluatePikuachNefesh CoercedTransgression.forbiddenRelations ctx = PikuachNefeshVerdict.giveLifeMartyrdom ∧ evaluatePikuachNefesh CoercedTransgression.murder ctx = PikuachNefeshVerdict.giveLifeMartyrdom := by intro ctx; exact ⟨rfl, rfl, rfl⟩

/-- [Yoma 82a:9] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): עוברה שהריחה בשר קודש או בשר חזיר -/
theorem yoma_82a_pregnant_smelling_forbidden_meat_may_eat : evaluatePikuachNefesh CoercedTransgression.eatingNonKosher ⟨false, false, false⟩ = PikuachNefeshVerdict.violateAndLive ∧ evaluatePikuachNefesh CoercedTransgression.eatingNonKosher ⟨false, false, false⟩ ≠ evaluatePikuachNefesh CoercedTransgression.idolatry ⟨false, false, false⟩ := by decide +kernel

/-- [Yoma 82a:13] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): מה רוצח יהרג ואל יעבור -/
theorem yoma_82a_betrothed_girl_like_murderer_yehareg : ∀ ctx : CoercionContext, evaluatePikuachNefesh CoercedTransgression.murder ctx = evaluatePikuachNefesh CoercedTransgression.forbiddenRelations ctx := by intro ctx; rfl

end Daf_82a

namespace Daf_83a
open Talmud.Semantics.Moed

/-- [Yoma 83a:2] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): חולה מאכילין אותו על פי בקיאין -/
theorem yoma_83a_sick_may_eat_when_pikuach_nefesh : Talmud.Semantics.Moed.yomKippurAfflictionPermitted Talmud.Semantics.Moed.YomKippurAffliction.eatingOrDrinking true = true := by decide +kernel

/-- [Yoma 83a:11] (mishnah, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מי שאחזו בולמוס — מאכילין אותו אפילו דברים טמאים -/
theorem yoma_83a_bulimus_eating_only_with_danger : Talmud.Semantics.Moed.yomKippurAfflictionPermitted Talmud.Semantics.Moed.YomKippurAffliction.eatingOrDrinking true = true ∧ Talmud.Semantics.Moed.yomKippurAfflictionPermitted Talmud.Semantics.Moed.YomKippurAffliction.eatingOrDrinking false = false := by decide +kernel

/-- [Yoma 83a:6] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): ספק נפשות הוא, וספק נפשות להקל -/
theorem yoma_83a_safek_nefashot_lehakel : ∀ a : Talmud.Semantics.Moed.YomKippurAffliction, Talmud.Semantics.Moed.yomKippurAfflictionPermitted a true = true := by intro a; rfl

end Daf_83a

namespace Daf_84a
open Talmud.Semantics.Shabbat

/-- [Yoma 84a:7] (kushya, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): ורבי יוחנן היכי עביד הכי -/
theorem yochanan_kushya_liable_without_danger_required_with : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended false = ShabbatVerdict.torahLiable ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.standardIntended true = ShabbatVerdict.requiredPikuachNefesh := by decide +kernel

/-- [Yoma 84a:7] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=3/3): שאני צפדינא הואיל ומתחיל בפה, וגומר בבני מעיים -/
theorem tzafdina_danger_overrides_any_intent : ∀ (s : ShabbatShitta) (i : MelachaIntent), evaluateMelacha s i true = ShabbatVerdict.requiredPikuachNefesh := by intro s i; simp [evaluateMelacha]

/-- [Yoma 84a:8] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=1/3): החושש בפיו מטילין לו סם בשבת -/
theorem danger_erases_shitta_difference : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false ∧ evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven true = evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven true := by decide +kernel

end Daf_84a

namespace Daf_84b
open Talmud.Semantics.MetaRules

/-- [Yoma 84b:13] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל קבוע כמחצה על מחצה דמי -/
theorem yoma_84b_kavua_half_on_half : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Yoma 84b:14] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש — מרובא פריש -/
theorem yoma_84b_parush_rov_standard : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true := by decide +kernel

/-- [Yoma 84b:15] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): תשעה גוים וישראל אחד באותה חצר -/
theorem yoma_84b_same_courtyard_kavua : permittedByEvidence EvidenceRule.standardRov ⟨true, false, false⟩ = false := by decide +kernel

end Daf_84b

end Talmud.Semantics.Corpus.Yoma
