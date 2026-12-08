import Talmud.Semantics.Liability
import Talmud.Semantics.Authority
import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Gittin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 22 | Verified theorems: 62 -/

namespace Talmud.Semantics.Corpus.Gittin

namespace Daf_24b
open Talmud.Semantics.Status

/-- [Gittin 24b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא קא משמע לן – דאין ברירה -/
theorem gittin_24b_ein_bereirah_torah_fails : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 24b:10] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): כתב לגרש את הגדולה – לא יגרש בו את הקטנה -/
theorem gittin_24b_torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true ↔ s = BereirahShitta.yeshBereirah := by intro s; cases s <;> decide

/-- [Gittin 24b:9] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): וסיפא למה לי -/
theorem gittin_24b_bereirah_dispute_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_24b

namespace Daf_25a
open Talmud.Semantics.Status

/-- [Gittin 25a:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אלמא אין ברירה -/
theorem gittin_25a_get_choice_bereirah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

/-- [Gittin 25a:13] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): לא שנא תולה בדעת עצמו ולא שנא תולה בדעת אחרים -/
theorem gittin_25a_rava_uniform_by_shitta : ∀ l : LawLevel, bereirahValid BereirahShitta.yeshBereirah l = true ∧ bereirahValid BereirahShitta.neverBereirah l = false := by intro l; cases l <;> decide

/-- [Gittin 25a:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בהא קאמר רבי יוחנן דאין ברירה -/
theorem gittin_25a_ein_bereirah_level_split : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

end Daf_25a

namespace Daf_25b
open Talmud.Semantics.Status

/-- [Gittin 25b:1] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרין -/
theorem gittin_25b_meir_vs_prohibitors : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 25b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): הא רבי שמעון, דתולה בדעת עצמו לית ליה ברירה -/
theorem gittin_25b_shimon_self_dependent : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 25b:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): תולה בדעת אחרים אית ליה ברירה -/
theorem gittin_25b_others_dependent_yesh : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_25b

namespace Daf_26a
open Talmud.Semantics.Status

/-- [Gittin 26a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אית להו ברירה -/
theorem yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 26a:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=3/3): אי אתה מודה שמא יבקע הנוד, ונמצא זה שותה טבלים למפרע -/
theorem ein_bereirah_fails_torah_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 26a:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): בין לרבי יהודה בין לרבי שמעון -/
theorem yesh_vs_never_bereirah_differ : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_26a

namespace Daf_35b
open Talmud.Semantics.Status

/-- [Gittin 35b:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): אין הבעל מיפר בקודמין -/
theorem husband_hafarah_not_retroactive : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Gittin 35b:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): נדר שהודר ברבים – יש לו הפרה; ואיכא למאן דאמר: אין לו הפרה -/
theorem public_vow_hafarah_dispute : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Gittin 35b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): וחכם מאי דשמע מיפר -/
theorem sage_hatarah_never_violates : ∀ c a : Fin 4, violatesVow CancelMode.hatarah c.val a.val = false := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.Authority

/-- [Gittin 36a:13] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ומי איכא מידי דמדאורייתא משמטא שביעית, והתקין הלל דלא משמטא -/
theorem gittin_36a_torah_shemitah_no_permanent_repeal : actionLawful RepealReading.rambam ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.strictEntrenchment ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false := by decide +kernel

/-- [Gittin 36a:13] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אמר אביי: בשביעית בזמן הזה, ורבי היא -/
theorem gittin_36a_abaye_rabbinic_shemitah_bypass : actionLawful RepealReading.rambam ⟨2,2⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨1,1⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ = true := by decide +kernel

/-- [Gittin 36a:11] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הלל התקין פרוסבול -/
theorem gittin_36a_prosbul_monetary_expropriation : actionLawful RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.monetaryExpropriation = true ∧ actionLawful RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, false⟩ CourtAction.monetaryExpropriation = false := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.Authority

/-- [Gittin 36b:3] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): שב ואל תעשה הוא -/
theorem abaye_shev_veal_taaseh_torah : actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.passiveSuspension = true ∧ actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Gittin 36b:3] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הפקר בית דין – הפקר -/
theorem rava_hefker_beit_din_monetary : actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.monetaryExpropriation = true ∧ actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.monetaryExpropriation = false := by decide +kernel

/-- [Gittin 36b:6] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חברו, אלא אם כן גדול הימנו בחכמה ובמנין -/
theorem no_repeal_unless_strictly_greater : actionLawful RepealReading.rambam ⟨5, 5⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨6, 5⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨6, 6⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

end Daf_36b

namespace Daf_42b
open Talmud.Semantics.Liability

/-- [Gittin 42b:4] (kushya, kernel=Liability, app_votes=2/3, stmt_votes=1/3): ושור אינו משלם אלא נזק -/
theorem shor_tam_pays_only_half_damage_muad_full : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Gittin 42b:5] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): כשהכהו אדם -/
theorem adam_pays_full_unlike_keren_tam : computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ∧ behaviorallyDistinct .adam .keren = true := by decide +kernel

end Daf_42b

namespace Daf_46b
open Talmud.Semantics.Status

/-- [Gittin 46b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): בעינן תנאי כפול -/
theorem rMeir_requires_doubled : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; cases t; simp_all [tenaiValid]

/-- [Gittin 46b:13] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בדלא כפליה לתנאיה -/
theorem undoubled_condition_void_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true := by decide +kernel

/-- [Gittin 46b:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי מאיר, דאמר: בעינן תנאי כפול -/
theorem rMeir_vs_rChanina_undoubled : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

end Daf_46b

namespace Daf_47b
open Talmud.Semantics.Status

/-- [Gittin 47b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=3/3): רבן שמעון בן גמליאל אומר -/
theorem gittin_47b_bereirah_torah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 47b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): עד כאן לא פליגי אלא דמר סבר -/
theorem gittin_47b_ein_bereirah_implies_yesh : ∀ l : LawLevel, bereirahValid BereirahShitta.einBereirah l = true → bereirahValid BereirahShitta.yeshBereirah l = true := by intro l h; rfl

end Daf_47b

namespace Daf_48b
open Talmud.Semantics.Liability

/-- [Gittin 48b:6] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הניזקין שמין להן בעידית -/
theorem nizakin_paid_from_best : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Gittin 48b:12] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דאורייתא היא -/
theorem shen_victim_domain_full_from_best_all_cases : allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.shen, Domain.victimDomain, s, o, false⟩ == Payment.fullFromBest)) = true := by decide +kernel

/-- [Gittin 48b:14] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מיטב שדהו ומיטב כרמו ישלם -/
theorem bor_best_payment_except_vessels : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

end Daf_48b

namespace Daf_72b
open Talmud.Semantics.Status

/-- [Gittin 72b:14] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): רבי יוסי אומר: כזה – גט -/
theorem gittin_72b_yose_vs_meir_tenai_validity : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Gittin 72b:14] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): כתבוהו בתוך שנים עשר חדש ונתנוהו לאחר שנים עשר חדש -/
theorem gittin_72b_void_condition_vs_valid_condition : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

end Daf_72b

namespace Daf_74a
open Talmud.Semantics.Status

/-- [Gittin 74a:7] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): אם נתנה לו בתוך שלשים יום, מגורשת; ואם לאו, אינה מגורשת -/
theorem gittin_74a_thirty_days_condition_rMeir : conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

/-- [Gittin 74a:6] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטך, על מנת שתתני לי מאתים זוז -/
theorem gittin_74a_valid_condition_both_shittot : (conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false) ∧ (conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false) := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.Status

/-- [Gittin 74b:18] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): ונתנה לו מדעתו, מגורשת; על כורחו, אינה מגורשת -/
theorem rava_al_menat_given_willingly : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Gittin 74b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): להודיעך כחו דרבי -/
theorem tenai_dispute_undoubled_condition : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

/-- [Gittin 74b:10] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): יכול להתיר את נדרו שלא על פי חכם -/
theorem hatarah_vs_no_cancel_violation : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

end Daf_74b

namespace Daf_75a
open Talmud.Semantics.Status

/-- [Gittin 75a:10] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן תנאי כפול -/
theorem gittin_75a_rmeir_requires_doubling : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Gittin 75a:12] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): תנאי קודם למעשה -/
theorem gittin_75a_rmeir_requires_condition_before_act : ∀ t : TenaiForm, t.condBeforeAct = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Gittin 75a:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא לא כפליה לתנאיה -/
theorem gittin_75a_undoubled_rmeir_vs_rchanina : tenaiValid TenaiShitta.rMeir { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

end Daf_75a

namespace Daf_75b
open Talmud.Semantics.Status

/-- [Gittin 75b:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן תנאי קודם למעשה -/
theorem gittin_75b_cond_before_act_required : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Gittin 75b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן הן קודם ללאו -/
theorem gittin_75b_pos_before_neg_required : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := false, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := false, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Gittin 75b:15] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): דמיקל בתנאי -/
theorem gittin_75b_lenient_in_condition_dispute : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_75b

namespace Daf_76a
open Talmud.Semantics.Status

/-- [Gittin 76a:3] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אף על פי שלא נתקיים התנאי, הרי זה גט; לפי שלא אמר לה -/
theorem rMeir_undoubled_condition_void_get_stands : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true := by decide +kernel

/-- [Gittin 76a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתקיים התנאי – הרי זה גט, ואם לאו – אינו גט -/
theorem sages_undoubled_condition_binding : conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) true = true := by decide +kernel

/-- [Gittin 76a:10] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): התם בדלא כפליה לתנאיה, הכא בדכפליה לתנאיה -/
theorem rMeir_resolution_doubled_vs_undoubled : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rMeir (⟨true, true, true, true, true⟩ : TenaiForm) false = false := by decide +kernel

/-- [Gittin 76a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין לך תנאי בכתובים, שאינו כפול -/
theorem rMeir_valid_implies_rChanina_valid : ∀ d p c a n : Bool, tenaiValid TenaiShitta.rMeir (⟨d, p, c, a, n⟩ : TenaiForm) = true → tenaiValid TenaiShitta.rChaninaBenGamliel (⟨d, p, c, a, n⟩ : TenaiForm) = true := by decide +kernel

end Daf_76a

namespace Daf_76b
open Talmud.Semantics.Status

/-- [Gittin 76b:4] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): הגיע לעכו וחזר -/
theorem abaye_doubled_condition_unmet : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Gittin 76b:2] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): תרי תנאי קאמר לה -/
theorem abaye_two_conditions_vs_single : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Gittin 76b:15] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יוסי אומר: כזה – גט -/
theorem act_before_condition_dispute : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_76b

namespace Daf_82a
open Talmud.Semantics.Status

/-- [Gittin 82a:9] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): מידי דהוה אכל תנאי דעלמא -/
theorem gittin_82a_ordinary_condition_follows_condMet : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } c = c := by decide +kernel

/-- [Gittin 82a:13] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): על מנת שלא תנשאי לפלוני -/
theorem gittin_82a_al_menat_condition_shitta_split : conditionalActHolds TenaiShitta.rMeir { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

end Daf_82a

namespace Daf_83b
open Talmud.Semantics.Status

/-- [Gittin 83b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין חכם מתיר כלום אלא בחרטה -/
theorem gittin_83b_hatarah_retroactive : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.none 2 1 = true := by decide +kernel

/-- [Gittin 83b:14] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): אשה נודרת ובעל מיפר -/
theorem gittin_83b_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Gittin 83b:16] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שלא תשתי יין -/
theorem gittin_83b_conditional_get_shitta_split : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) false = false := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.Status

/-- [Gittin 84a:14] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אינו אלא כמפליגה בדברים, וכשר -/
theorem impossible_condition_get_stands : ∀ (s : TenaiShitta) (t : TenaiForm) (c : Bool), t.achievable = false → conditionalActHolds s t c = true := by intro s t c h; simp [conditionalActHolds, tenaiValid, h]

/-- [Gittin 84a:15] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא אי אפשר – תנאו בטל -/
theorem impossible_condition_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.achievable = false → tenaiValid s t = false := by intro s t h; simp [tenaiValid, h]

/-- [Gittin 84a:16] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): אמר אביי: היא היא. רבא אמר: אפשר דאכלה ולקיא -/
theorem achievable_vs_impossible_unmet_condition : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, false, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

end Daf_84a

namespace Daf_84b
open Talmud.Semantics.Status

/-- [Gittin 84b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): וכל המתנה על מה שכתוב בתורה – תנאו בטל -/
theorem gittin_84b_against_torah_invalid : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false := by decide +kernel

/-- [Gittin 84b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ותיפוק ליה דמתנה על מה שכתוב בתורה הוא -/
theorem gittin_84b_void_condition_act_stands : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) false = true := by decide +kernel

/-- [Gittin 84b:2] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתקיים התנאי – הרי זה גט; ואם לאו – אינו גט -/
theorem gittin_84b_valid_condition_decides : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_84b

end Talmud.Semantics.Corpus.Gittin
