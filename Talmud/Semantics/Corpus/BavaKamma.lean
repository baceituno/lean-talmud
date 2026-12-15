import Talmud.Semantics.Liability
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.CivilLaw

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bava Kamma.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 92 | Verified theorems: 281 -/

namespace Talmud.Semantics.Corpus.BavaKamma

namespace Daf_2a
open Talmud.Semantics.Liability

/-- [Bava Kamma 2a:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): לא הרי השור כהרי המבעה, ולא הרי המבעה כהרי השור -/
theorem bk2a_lo_harei_profiles_distinct : allProfilesDistinct = true := by decide +kernel

/-- [Bava Kamma 2a:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא זה וזה שיש בהן רוח חיים, כהרי האש שאין בו רוח חיים -/
theorem bk2a_ruach_chaim_vs_esh : (profileOf .keren).isAlive = true ∧ (profileOf .shen).isAlive = true ∧ (profileOf .esh).isAlive = false := by decide +kernel

/-- [Bava Kamma 2a:3] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא זה וזה שדרכן לילך ולהזיק, כהרי הבור שאין דרכו לילך ולהזיק -/
theorem bk2a_moves_vs_bor : (profileOf .keren).movesToDamage = true ∧ (profileOf .shen).movesToDamage = true ∧ (profileOf .bor).movesToDamage = false := by decide +kernel

/-- [Bava Kamma 2a:4] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): וכשהזיק – חב המזיק לשלם תשלומי נזק, במיטב הארץ -/
theorem bk2a_common_denominator_full_payment : propertyTorts.all (fun t => computePayment ⟨t, .victimDomain, .muad, .animalOrProduce, false⟩ == .fullFromBest) = true := by decide +kernel

end Daf_2a

namespace Daf_2b
open Talmud.Semantics.Liability

/-- [Bava Kamma 2b:3] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שלשה אבות נאמרו בשור -/
theorem three_avot_of_shor : avCovers MavehReading.rav MishnahAv.shor = [TortCategory.keren, TortCategory.shen, TortCategory.regel] := by decide +kernel

/-- [Bava Kamma 2b:7] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בין תם למועד -/
theorem keren_tam_muad_distinction : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 2b:14] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): יש הנאה להזיקה -/
theorem shen_benefit_unlike_keren : (profileOf TortCategory.shen).benefitFromDamage = true ∧ (profileOf TortCategory.keren).benefitFromDamage = false := by decide +kernel

/-- [Bava Kamma 2b:18] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אלא תולדה דקרן כקרן, וכי קאמר רב פפא – אשן ורגל -/
theorem keren_distinct_from_shen_and_regel : behaviorallyDistinct TortCategory.keren TortCategory.shen = true ∧ behaviorallyDistinct TortCategory.keren TortCategory.regel = true := by decide +kernel

end Daf_2b

namespace Daf_3a
open Talmud.Semantics.Liability

/-- [Bava Kamma 3a:10] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא שנא שלחה שלוחי, לא שנא דאזל ממילא -/
theorem shen_regel_same_payment_all_cases : allDomains.all (fun d => allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨.shen, d, s, o, false⟩ == computePayment ⟨.regel, d, s, o, false⟩))) = true := by decide +kernel

/-- [Bava Kamma 3a:12] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): או רגל דהזיקו מצוי, או שן דיש הנאה להזיקו -/
theorem shen_benefits_regel_does_not : (profileOf .shen).benefitFromDamage = true ∧ (profileOf .regel).benefitFromDamage = false ∧ (profileOf .shen).propensityFromStart = true ∧ (profileOf .regel).propensityFromStart = true := by decide +kernel

/-- [Bava Kamma 3a:13] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מכדי שקולין הן, ויבאו שניהם -/
theorem shen_regel_mutually_distinct : hasUniqueFeatureAgainst .shen .regel = true ∧ hasUniqueFeatureAgainst .regel .shen = true := by decide +kernel

/-- [Bava Kamma 3a:22] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בין לרב ובין לשמואל, היינו בור -/
theorem bor_public_vessel_exempt_animal_liable : computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.bor, .publicDomain, .tam, .vessel, false⟩ = .exempt := by decide +kernel

end Daf_3a

namespace Daf_3b
open Talmud.Semantics.Liability

/-- [Bava Kamma 3b:13] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): מבעה זה אדם, ושמואל אמר: מבעה זה השן -/
theorem rav_shmuel_maveh_dispute : avCovers MavehReading.rav MishnahAv.maveh = [TortCategory.adam] ∧ avCovers MavehReading.shmuel MishnahAv.maveh = [TortCategory.shen] ∧ avCovers MavehReading.rav MishnahAv.maveh ≠ avCovers MavehReading.shmuel MishnahAv.maveh := by decide +kernel

/-- [Bava Kamma 3b:19] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא ראי הקרן – שאין הנאה להזיקו, כראי השן – שיש הנאה להזיקה -/
theorem keren_no_benefit_shen_benefit : (profileOf TortCategory.keren).benefitFromDamage = false ∧ (profileOf TortCategory.shen).benefitFromDamage = true ∧ hasUniqueFeatureAgainst TortCategory.keren TortCategory.shen = true := by decide +kernel

/-- [Bava Kamma 3b:7] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דכח אחר מעורב בהן -/
theorem esh_unique_external_force : (profileOf TortCategory.esh).needsExternalForce = true ∧ (propertyTorts.filter fun t => (profileOf t).needsExternalForce) = [TortCategory.esh] := by decide +kernel

/-- [Bava Kamma 3b:12] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): לפוטרה ברשות הרבים -/
theorem regel_exempt_in_public_domain : computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.Liability

/-- [Bava Kamma 4a:4] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ולא ראי השן – שיש הנאה להזיקו, כראי הקרן – שאין הנאה להזיקו -/
theorem shen_benefit_keren_none : (profileOf .shen).benefitFromDamage = true ∧ (profileOf .keren).benefitFromDamage = false ∧ hasUniqueFeatureAgainst .shen .keren = true := by decide +kernel

/-- [Bava Kamma 4a:7] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא ראי השן – שיש הנאה להזיקו, כראי הרגל – שאין הנאה להזיקו -/
theorem shen_regel_benefit_distinction : (profileOf .regel).benefitFromDamage = false ∧ (profileOf .shen).benefitFromDamage = true ∧ hasUniqueFeatureAgainst .regel .shen = true := by decide +kernel

/-- [Bava Kamma 4a:9] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): במועדין מתחילתן קמיירי, בתמין ולבסוף מועדין לא קמיירי -/
theorem keren_tam_vs_muad_payment : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 4a:16] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אדם דרכו להזיק?! בישן -/
theorem adam_propensity_vs_keren : (profileOf .adam).propensityFromStart = true ∧ (profileOf .keren).propensityFromStart = false ∧ behaviorallyDistinct .keren .adam = true := by decide +kernel

end Daf_4a

namespace Daf_4b
open Talmud.Semantics.Liability

/-- [Bava Kamma 4b:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): תני: אדם – שמירת גופו עליו -/
theorem rav_maveh_is_adam_not_shmuel : avCovers MavehReading.rav MishnahAv.maveh = [TortCategory.adam] ∧ TortCategory.adam ∉ avCovers MavehReading.shmuel MishnahAv.maveh := by decide +kernel

/-- [Bava Kamma 4b:6] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בשלמא לשמואל – בנזקי ממון קמיירי -/
theorem shmuel_only_property_torts_rav_includes_nonproperty : (∀ a ∈ [MishnahAv.shor, MishnahAv.bor, MishnahAv.maveh, MishnahAv.hever], ∀ t ∈ avCovers MavehReading.shmuel a, t ∈ propertyTorts) ∧ (∃ a ∈ [MishnahAv.shor, MishnahAv.bor, MishnahAv.maveh, MishnahAv.hever], ∃ t ∈ avCovers MavehReading.rav a, t ∉ propertyTorts) := by decide +kernel

/-- [Bava Kamma 4b:6] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): תנא אדם – וכל מילי דאדם -/
theorem adam_distinct_from_shor_torts : behaviorallyDistinct TortCategory.adam TortCategory.keren = true ∧ behaviorallyDistinct TortCategory.adam TortCategory.shen = true ∧ behaviorallyDistinct TortCategory.adam TortCategory.regel = true := by decide +kernel

end Daf_4b

namespace Daf_5a
open Talmud.Semantics.Liability

/-- [Bava Kamma 5a:4] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מגופו משלם, ואינו משלם מן העלייה -/
theorem tam_pays_from_body_not_aliyah : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 5a:16] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כולן כאבות לשלם ממיטב -/
theorem all_toldot_pay_from_best : computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.regel, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 5a:18] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא הרי השור כהרי המבעה -/
theorem keren_shen_behaviorally_distinct : behaviorallyDistinct .keren .shen = true ∧ behaviorallyDistinct .bor .keren = true ∧ allProfilesDistinct = true := by decide +kernel

/-- [Bava Kamma 5a:19] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא זה וזה שיש בהן רוח חיים -/
theorem shen_regel_alive_bor_not : (profileOf .shen).isAlive = true ∧ (profileOf .regel).isAlive = true ∧ (profileOf .bor).isAlive = false ∧ hasUniqueFeatureAgainst .bor .shen = true := by decide +kernel

end Daf_5a

namespace Daf_5b
open Talmud.Semantics.Liability

/-- [Bava Kamma 5b:2] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מה לכולהו שכן מועדין מתחילתן -/
theorem keren_unique_not_muad_from_start : (profileOf .keren).propensityFromStart = false ∧ ([TortCategory.shen, TortCategory.regel, TortCategory.bor, TortCategory.esh].all fun b => (profileOf b).propensityFromStart) = true := by decide +kernel

/-- [Bava Kamma 5b:5] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לחלק בין תמה למועדת -/
theorem keren_tam_vs_muad_payment : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 5b:6] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לפוטרן ברשות הרבים -/
theorem shen_regel_exempt_in_public : computePayment ⟨.shen, .publicDomain, .muad, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.regel, .publicDomain, .muad, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.shen, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.regel, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 5b:7] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): לפטור בו את הכלים -/
theorem bor_exempts_vessels_only : computePayment ⟨.bor, .publicDomain, .tam, .vessel, false⟩ = .exempt ∧ computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

end Daf_5b

namespace Daf_6a
open Talmud.Semantics.Liability

/-- [Bava Kamma 6a:4] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=2/3): דכח אחר מעורב בו -/
theorem esh_needs_external_force_unlike_bor : (profileOf TortCategory.esh).needsExternalForce = true ∧ (profileOf TortCategory.bor).needsExternalForce = false := by decide +kernel

/-- [Bava Kamma 6a:8] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שכן אין כח אחר מעורב בו -/
theorem bor_esh_mutually_unique_features : hasUniqueFeatureAgainst TortCategory.bor TortCategory.esh = true ∧ hasUniqueFeatureAgainst TortCategory.esh TortCategory.bor = true := by decide +kernel

/-- [Bava Kamma 6a:10] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שכן דרכו לילך ולהזיק -/
theorem esh_moves_to_damage_bor_does_not : (profileOf TortCategory.esh).movesToDamage = true ∧ (profileOf TortCategory.bor).movesToDamage = false := by decide +kernel

/-- [Bava Kamma 6a:19] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא ראי זה כראי זה -/
theorem property_torts_profiles_pairwise_distinct : allProfilesDistinct = true := by decide +kernel

end Daf_6a

namespace Daf_6b
open Talmud.Semantics.Liability

/-- [Bava Kamma 6b:2] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שכן דרכו לילך ולהזיק -/
theorem shor_moves_bor_does_not : (profileOf TortCategory.keren).movesToDamage = true ∧ (profileOf TortCategory.regel).movesToDamage = true ∧ (profileOf TortCategory.bor).movesToDamage = false := by decide +kernel

/-- [Bava Kamma 6b:3] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בור תוכיח! וחזר הדין -/
theorem bor_regel_mutual_uniqueness : hasUniqueFeatureAgainst TortCategory.bor TortCategory.regel = true ∧ hasUniqueFeatureAgainst TortCategory.regel TortCategory.bor = true ∧ allProfilesDistinct = true := by decide +kernel

/-- [Bava Kamma 6b:7] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שכן תחילת עשייתו לנזק -/
theorem bor_made_for_damage_unlike_keren : (profileOf TortCategory.bor).propensityFromStart = true ∧ (profileOf TortCategory.keren).propensityFromStart = false ∧ (profileOf TortCategory.bor).isAlive = false := by decide +kernel

end Daf_6b

namespace Daf_9b
open Talmud.Semantics.Liability

/-- [Bava Kamma 9b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=3/3): שהבור תחילת עשייתו לנזק, ומועד מתחילתו -/
theorem bor_mu_ad_from_start_unlike_shor : (profileOf TortCategory.bor).propensityFromStart = true ∧ (profileOf TortCategory.keren).propensityFromStart = false := by decide +kernel

/-- [Bava Kamma 9b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ודרכו לילך ולהזיק; מה שאין כן בבור -/
theorem shor_moves_to_damage_bor_does_not : (profileOf TortCategory.keren).movesToDamage = true ∧ (profileOf TortCategory.bor).movesToDamage = false := by decide +kernel

/-- [Bava Kamma 9b:9] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חב המזיק לשלם תשלומי נזק במיטב הארץ -/
theorem damage_paid_from_best_bor_esh_muad_keren : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 9b:17] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חומר בשור מבבור, חומר בבור מבשור -/
theorem shor_bor_each_has_stringency_and_differ : hasUniqueFeatureAgainst TortCategory.keren TortCategory.bor = true ∧ hasUniqueFeatureAgainst TortCategory.bor TortCategory.keren = true ∧ behaviorallyDistinct TortCategory.keren TortCategory.bor = true := by decide +kernel

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.Liability

/-- [Bava Kamma 10a:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שהאש מועדת מתחילתה -/
theorem esh_muad_from_start_unlike_keren : (profileOf TortCategory.esh).propensityFromStart = true ∧ (profileOf TortCategory.keren).propensityFromStart = false := by decide +kernel

/-- [Bava Kamma 10a:4] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שהאש דרכה לילך ולהזיק -/
theorem esh_moves_to_damage_bor_does_not : (profileOf TortCategory.esh).movesToDamage = true ∧ (profileOf TortCategory.bor).movesToDamage = false := by decide +kernel

/-- [Bava Kamma 10a:6] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דמחייב על נזקי כלים בבור -/
theorem bor_vessels_exempt_standard_rule : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 10a:8] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שייר טמון -/
theorem esh_hidden_item_exempt_omitted : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_10a

namespace Daf_11b
open Talmud.Semantics.CivilLaw

/-- [Bava Kamma 11b:8] (machloket, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): שומר חנם שמסר לשומר שכר -/
theorem bk_11b_upgrade_chinam_to_sachar : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Kamma 11b:9] (machloket, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): שומר שכר שמסר לשומר חנם -/
theorem bk_11b_downgrade_sachar_to_chinam : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true := by decide +kernel

end Daf_11b

namespace Daf_13b
open Talmud.Semantics.Liability

/-- [Bava Kamma 13b:21] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): תם – משלם חצי נזק, ומועד – משלם נזק שלם -/
theorem keren_tam_half_muad_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 13b:18] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): חצר השותפין – חייב בה על השן ועל הרגל -/
theorem shared_courtyard_shen_regel_liable : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 13b:19] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לאתויי קרן -/
theorem keren_liable_where_shen_regel_exempt : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

end Daf_13b

namespace Daf_14a
open Talmud.Semantics.Liability

/-- [Bava Kamma 14a:5] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): כל שהוא רשות לניזק ולא למזיק – חייב בכל -/
theorem victim_domain_full_liability_shen_regel : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 14a:6] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פטור בה על השן ועל הרגל -/
theorem shared_domain_shen_regel_exempt_keren_pays : computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 14a:26] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לגבי קרן – הויא לה רשות הרבים -/
theorem split_domain_shen_victim_keren_public : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

/-- [Bava Kamma 14a:22] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): משונה קרן בחצר הניזק, חצי נזק הוא דמשלם -/
theorem rabbanan_keren_victim_domain_half_tam : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_14a

namespace Daf_15a
open Talmud.Semantics.Liability

/-- [Bava Kamma 15a:20] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שהתם משלם חצי נזק -/
theorem tam_pays_half_from_body : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 15a:20] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ומועד משלם נזק שלם -/
theorem muad_pays_full_from_best : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 15a:18] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חדא בתם, וחדא במועד -/
theorem tam_muad_payments_differ : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ ≠ computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩ := by decide +kernel

end Daf_15a

namespace Daf_15b
open Talmud.Semantics.Liability

/-- [Bava Kamma 15b:21] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): השן – מועדת לאכול את הראוי לה -/
theorem shen_regel_victim_domain_full : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 15b:24] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): משונה קרן בחצר הניזק, חצי נזק הוא דמשלם -/
theorem keren_tam_victim_domain_half : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 15b:21] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ושור המועד; ושור המזיק ברשות הניזק; והאדם -/
theorem keren_muad_full_tam_not_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.fullFromBest := by decide +kernel

end Daf_15b

namespace Daf_16a
open Talmud.Semantics.Liability

/-- [Bava Kamma 16a:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ושן ורגל מועדין מתחילתן -/
theorem shen_regel_muad_from_start : (profileOf .shen).propensityFromStart = true ∧ (profileOf .regel).propensityFromStart = true ∧ (profileOf .keren).propensityFromStart = false := by decide +kernel

/-- [Bava Kamma 16a:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): והיכן העדתן? בחצר הניזק -/
theorem shen_regel_pay_in_victim_domain : computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.regel, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt := by decide +kernel

/-- [Bava Kamma 16a:7] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חמשה תמים הן. ואם הועדו – חמשתן מועדין -/
theorem keren_tam_half_muad_full : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 16a:8] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מחלוקת רבי טרפון ורבנן -/
theorem keren_tam_victim_domain_rabbinic_differs_from_shen : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ := by decide +kernel

end Daf_16a

namespace Daf_16b
open Talmud.Semantics.Liability

/-- [Bava Kamma 16b:16] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=3/3): שהתם משלם חצי נזק מגופו, ומועד משלם נזק שלם מן העלייה -/
theorem tam_half_body_muad_full_best : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 16b:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): דהוי ליה שן ברשות הרבים, ופטור -/
theorem shen_public_exempt_private_full : computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 16b:6] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): טרפה בהמה ואכלה בשר – משלם נזק שלם -/
theorem beraita_victim_domain_full_payment : computePayment ⟨.regel, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.shen, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 16b:14] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): גבי תולדה דקרן בעי למיתנייה -/
theorem keren_shen_behaviorally_distinct : behaviorallyDistinct .keren .shen = true ∧ computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ := by decide +kernel

end Daf_16b

namespace Daf_17a
open Talmud.Semantics.Liability

/-- [Bava Kamma 17a:13] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לשבר בדרך הלוכה -/
theorem regel_walking_full_payment : computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 17a:14] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): היתה מבעטת, או שהיו צרורות מנתזין מתחת רגליה -/
theorem kicking_pebbles_half_payment : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 17a:14] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): על הראשון משלם נזק שלם, ועל האחרון משלם חצי נזק -/
theorem first_full_last_half_distinct : computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ∧ behaviorallyDistinct TortCategory.regel TortCategory.keren = true := by decide +kernel

end Daf_17a

namespace Daf_17b
open Talmud.Semantics.Liability

/-- [Bava Kamma 17b:7] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בהמה שנכנסה לחצר הניזק -/
theorem regel_in_victim_courtyard_pays_full : computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 17b:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): השן מועדת -/
theorem shen_victim_domain_full_all_cases : (allStatuses.all fun s => allObjects.all fun o => computePayment ⟨TortCategory.shen, Domain.victimDomain, s, o, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 17b:1] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): היינו רגל היינו בהמה -/
theorem shen_regel_payment_indistinct : behaviorallyDistinct TortCategory.shen TortCategory.regel = false := by decide +kernel

end Daf_17b

namespace Daf_18b
open Talmud.Semantics.Liability

/-- [Bava Kamma 18b:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חצי נזק – דשני ולא אייעד -/
theorem bk18b_tam_pays_half : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 18b:2] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): נזק שלם – כגון דאייעד -/
theorem bk18b_muad_pays_full : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 18b:2] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מר סבר יש העדאה לצרורות, ומר סבר אין העדאה לצרורות -/
theorem bk18b_haadah_changes_payment : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

end Daf_18b

namespace Daf_19a
open Talmud.Semantics.Liability

/-- [Bava Kamma 19a:16] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): מסתברא, תולדה דרגל הוא -/
theorem bk19a_kicked_pebbles_regel_public_exempt : computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 19a:19] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ברשות הניזק, אבל ברשות הרבים -/
theorem bk19a_regel_domain_split : computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 19a:16] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לקרן מדמינן ליה -/
theorem bk19a_keren_vs_regel_public : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.halfFromBody ∧ behaviorallyDistinct TortCategory.keren TortCategory.regel = true := by decide +kernel

end Daf_19a

namespace Daf_19b
open Talmud.Semantics.Liability

/-- [Bava Kamma 19b:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אין חצי נזק חלוק לא לרשות היחיד ולא לרשות הרבים -/
theorem yochanan_half_damage_both_domains : computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

/-- [Bava Kamma 19b:12] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אבל ברשות הרבים – פטור -/
theorem shen_public_domain_exempt_but_victim_full : computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 19b:15] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בהמה שנכנסה לחצר הניזק, ואכלה אוכלין הראויין לה -/
theorem beraita_shen_victim_domain_full_and_distinct_from_keren : computePayment ⟨.shen, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest ∧ behaviorallyDistinct .keren .shen = true := by decide +kernel

end Daf_19b

namespace Daf_20a
open Talmud.Semantics.Liability

/-- [Bava Kamma 20a:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): גבי חברתה – כחצר הניזק דמי -/
theorem ilfa_shen_victim_domain_vs_public : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 20a:6] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אכלה בפנים – חייבת, אכלה בחוץ – פטורה -/
theorem rabbi_chiya_shen_public_always_exempt : ∀ s ∈ allStatuses, ∀ o ∈ allObjects, computePayment ⟨TortCategory.shen, Domain.publicDomain, s, o, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 20a:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חייביה רבא אליפתא ואדנא נזק שלם -/
theorem rava_full_damage_turnip_and_barrel : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_20a

namespace Daf_21a
open Talmud.Semantics.Liability

/-- [Bava Kamma 21a:13] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מפתח החנות – משלמת מה שנהנית -/
theorem shen_victim_domain_pays_always : allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.shen, Domain.victimDomain, s, o, false⟩ == Payment.fullFromBest)) = true := by decide +kernel

/-- [Bava Kamma 21a:10] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כיצד משלמת מה שנהנית וכו׳ -/
theorem shen_public_domain_exempt : allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.shen, Domain.publicDomain, s, o, false⟩ == Payment.exempt)) = true := by decide +kernel

/-- [Bava Kamma 21a:10] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כיצד משלמת מה שנהנית וכו׳ -/
theorem shen_regel_same_but_bor_distinct : behaviorallyDistinct TortCategory.shen TortCategory.regel = false ∧ behaviorallyDistinct TortCategory.shen TortCategory.bor = true := by decide +kernel

end Daf_21a

namespace Daf_21b
open Talmud.Semantics.Liability

/-- [Bava Kamma 21b:7] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משלם נזק שלם, מפני שהן מועדין -/
theorem bk21b_dog_goat_jump_full : computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.muad, DamagedObject.vessel, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 21b:7] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ועל הגדיש משלם חצי נזק -/
theorem bk21b_stack_half_damage : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.vessel, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 21b:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא ברשות הרבים -/
theorem bk21b_public_domain_exempt_eating : computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_21b

namespace Daf_22a
open Talmud.Semantics.Liability

/-- [Bava Kamma 22a:1] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פטור מנזק שלם, וחייבין בחצי נזק -/
theorem jumping_animal_half_not_full : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ .fullFromBest := by decide +kernel

/-- [Bava Kamma 22a:8] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): על חררה ועל מקום גחלת משלם נזק שלם -/
theorem esh_full_on_ordinary_exempt_on_hidden : computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.esh, .victimDomain, .tam, .hiddenItem, false⟩ = .exempt := by decide +kernel

/-- [Bava Kamma 22a:4] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): האי – לא מכחו קאזיל -/
theorem esh_needs_external_force_unlike_adam : (profileOf .esh).movesToDamage = true ∧ (profileOf .esh).needsExternalForce = true ∧ (profileOf .adam).needsExternalForce = false := by decide +kernel

end Daf_22a

namespace Daf_22b
open Talmud.Semantics.Liability

/-- [Bava Kamma 22b:4] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כשהצית בגופו של עבד, דקם ליה בדרבה מיניה -/
theorem esh_slave_body_capital_exempt : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 22b:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): המדליק את הגדיש, והיה גדי כפות לו -/
theorem esh_bound_kid_full_payment : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 22b:3] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בשלמא למאן דאמר אשו משום חציו -/
theorem esh_not_reducible_to_adam : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.fullFromBest ∧ behaviorallyDistinct TortCategory.esh TortCategory.adam = true := by decide +kernel

end Daf_22b

namespace Daf_23a
open Talmud.Semantics.Liability

/-- [Bava Kamma 23a:2] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): טמון באש דפטר רחמנא -/
theorem esh_hidden_item_exempt : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.muad, DamagedObject.hiddenItem, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 23a:10] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ובער בשדה אחר -/
theorem esh_damage_in_other_field_full : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 23a:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): למאן דאמר אשו משום חציו -/
theorem esh_hidden_differs_from_visible_and_bor : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ ≠ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ∧ behaviorallyDistinct TortCategory.esh TortCategory.bor = true := by decide +kernel

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.Liability

/-- [Bava Kamma 23b:16] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): איזהו תם ואיזהו מועד -/
theorem tam_muad_keren_payment : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 23b:3] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שן דחייב רחמנא היכי משכחת לה -/
theorem shen_liable_only_in_victim_domain : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 23b:12] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בעלים פטורין מן הכופר מאי טעמא -/
theorem capital_case_exempts_payment : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_23b

namespace Daf_24a
open Talmud.Semantics.Liability

/-- [Bava Kamma 24a:6] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ותם – שיהו התינוקות ממשמשין בו ואינו נוגח -/
theorem keren_tam_pays_half : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

/-- [Bava Kamma 24a:6] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): איזהו מועד – כל שהעידו בו שלשה ימים -/
theorem keren_muad_pays_full : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 24a:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ריחק נגיחותיו – חייב -/
theorem keren_never_exempt_by_domain : allDomains.all (fun d => computePayment ⟨.keren, d, .tam, .animalOrProduce, false⟩ != .exempt) = true := by decide +kernel

end Daf_24a

namespace Daf_24b
open Talmud.Semantics.Liability

/-- [Bava Kamma 24b:12] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=3/3): ברשות הרבים – משלם חצי נזק -/
theorem keren_tam_public_half : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 24b:12] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): וחכמים אומרים: חצי נזק -/
theorem sages_keren_victim_half_not_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 24b:13] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ומה במקום שהקל על השן ועל הרגל -/
theorem shen_regel_exempt_public_full_victim : computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 24b:14] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דיו לבא מן הדין -/
theorem dayo_keren_same_half_all_domains : allDomains.all (fun d => computePayment ⟨TortCategory.keren, d, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ == Payment.halfFromBody) = true := by decide +kernel

end Daf_24b

namespace Daf_25a
open Talmud.Semantics.MetaRules

/-- [Bava Kamma 25a:2] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): דיו לבא מן הדין – להיות כנדון -/
theorem chachamim_dayo_caps_at_half : Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.chachamim Talmud.Semantics.MetaRules.PenaltyTier.half Talmud.Semantics.MetaRules.PenaltyTier.full = Talmud.Semantics.MetaRules.PenaltyTier.half := by decide +kernel

/-- [Bava Kamma 25a:5] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ואתא קל וחומר ואייתי חצי נזק אחרינא, ונעשה נזק שלם -/
theorem rTarfon_drops_dayo_when_vacuous : Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.rTarfon Talmud.Semantics.MetaRules.PenaltyTier.half Talmud.Semantics.MetaRules.PenaltyTier.full = Talmud.Semantics.MetaRules.PenaltyTier.full := by decide +kernel

/-- [Bava Kamma 25a:2] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מה ברשות הרבים – חצי נזק, אף ברשות הניזק – חצי נזק -/
theorem tarfon_chachamim_disagree_on_keren : Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.rTarfon Talmud.Semantics.MetaRules.PenaltyTier.half Talmud.Semantics.MetaRules.PenaltyTier.full ≠ Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.chachamim Talmud.Semantics.MetaRules.PenaltyTier.half Talmud.Semantics.MetaRules.PenaltyTier.full := by decide +kernel

/-- [Bava Kamma 25a:4] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): היכא דלא מפריך קל וחומר – אית ליה דיו -/
theorem tarfon_applies_dayo_when_not_vacuous : Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.rTarfon Talmud.Semantics.MetaRules.PenaltyTier.full Talmud.Semantics.MetaRules.PenaltyTier.full = Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.chachamim Talmud.Semantics.MetaRules.PenaltyTier.full Talmud.Semantics.MetaRules.PenaltyTier.full ∧ Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.rTarfon Talmud.Semantics.MetaRules.PenaltyTier.exempt Talmud.Semantics.MetaRules.PenaltyTier.full = Talmud.Semantics.MetaRules.kerenInVictimDomain Talmud.Semantics.MetaRules.DayoShitta.chachamim Talmud.Semantics.MetaRules.PenaltyTier.exempt Talmud.Semantics.MetaRules.PenaltyTier.full := by decide +kernel

end Daf_25a

namespace Daf_25b
open Talmud.Semantics.MetaRules

/-- [Bava Kamma 25b:4] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אימא: אהני קל וחומר לטומאת ערב -/
theorem dayo_tarfon_vs_chachamim_diverge : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

/-- [Bava Kamma 25b:4] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ואהני דיו לאפוקי טומאת שבעה -/
theorem chachamim_dayo_always_caps : ∀ b u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim b u = b := by intro b u; rfl

/-- [Bava Kamma 25b:14] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ומה קרן, שברשות הניזק אינו משלם אלא חצי נזק -/
theorem tarfon_agrees_with_chachamim_unless_half : ∀ b u : PenaltyTier, b ≠ PenaltyTier.half → kerenInVictimDomain DayoShitta.rTarfon b u = kerenInVictimDomain DayoShitta.chachamim b u := by intro b u h; cases b <;> first | rfl | (exact absurd rfl h)

end Daf_25b

namespace Daf_26a
open Talmud.Semantics.Liability

/-- [Bava Kamma 26a:4] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): תשלומין מעליא -/
theorem shen_regel_victim_domain_full_not_half : computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.regel, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.regel, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ .halfFromBody := by decide +kernel

/-- [Bava Kamma 26a:5] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): קרן, שברשות הניזק חצי נזק -/
theorem keren_tam_half_in_both_domains : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 26a:3] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שן ורגל, שברשות הרבים פטורה -/
theorem shen_regel_exempt_public_keren_not : computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.regel, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ ≠ .exempt := by decide +kernel

/-- [Bava Kamma 26a:22] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משלם נזק שלם -/
theorem adam_pays_full_damage : computePayment ⟨.adam, .publicDomain, .muad, .vessel, false⟩ = .fullFromBest ∧ computePayment ⟨.adam, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

end Daf_26a

namespace Daf_26b
open Talmud.Semantics.Liability

/-- [Bava Kamma 26b:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=3/3): לחייבו על השוגג כמזיד, ועל האונס כרצון -/
theorem adam_full_payment_all_circumstances : (allDomains.all fun d => allStatuses.all fun s => allObjects.all fun o => computePayment ⟨TortCategory.adam, d, s, o, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 26b:8] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): נתכוין לזרוק ארבע, וזרק שמנה; לענין נזקין – חייב -/
theorem adam_liable_in_public_unlike_regel : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

end Daf_26b

namespace Daf_27a
open Talmud.Semantics.Liability

/-- [Bava Kamma 27a:13] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): המניח את הכד ברשות הרבים, ובא אחר ונתקל בה ושברה – פטור -/
theorem bor_vessel_broken_exempt : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 27a:13] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ואם הוזק בה – בעל החבית חייב בנזקו -/
theorem bor_nonvessel_damage_full : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ≠ Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 27a:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): נפל מראש הגג ברוח שאינה מצויה, והזיק ובייש – חייב על הנזק -/
theorem adam_fall_damage_full : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_27a

namespace Daf_28a
open Talmud.Semantics.Liability

/-- [Bava Kamma 28a:15] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): המניח את הכד ברשות הרבים, ובא אחר ונתקל בה ושברה – פטור -/
theorem bor_vessel_public_exempt : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 28a:16] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הוא הדין אפילו שברה -/
theorem bor_vessel_exempt_all_domains : ∀ d ∈ allDomains, computePayment ⟨TortCategory.bor, d, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 28a:30] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): נשברה כדו ברשות הרבים, והוחלק אחד במים או שלקה בחרסית – חייב -/
theorem bor_public_nonvessel_full_payment : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_28a

namespace Daf_28b
open Talmud.Semantics.Liability

/-- [Bava Kamma 28b:5] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): חייב על הבהמה, ופטור על הכלים -/
theorem bor_animal_liable_vessel_exempt : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 28b:3] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אבל לענין נזקין – אדם חייב, וכלים פטורין -/
theorem adam_liable_for_vessels_but_bor_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 28b:19] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): וכי תימא הני מילי לענין קטלא, אבל לענין נזקין – חייב -/
theorem capital_exempts_but_nezikin_liable : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_28b

namespace Daf_29b
open Talmud.Semantics.Liability

/-- [Bava Kamma 29b:20] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=3/3): החופר בור ברשות הרבים, ונפל לתוכו שור או חמור ומת – חייב -/
theorem bor_public_animal_full_payment : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 29b:8] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בור ברשות הרבים, וחמץ משש שעות ולמעלה -/
theorem bor_public_liable_unlike_shen : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ (profileOf TortCategory.bor).exemptInPublic = false := by decide +kernel

/-- [Bava Kamma 29b:18] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מכלל דחיובא דבור – ברשות הרבים הוא -/
theorem bor_liability_same_in_public_and_victim_domain : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

end Daf_29b

namespace Daf_30a
open Talmud.Semantics.Liability

/-- [Bava Kamma 30a:3] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): המצניע את הקוץ ואת הזכוכית -/
theorem hiding_thorn_liable_full : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 30a:13] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): חייב בעל הבור -/
theorem bor_owner_liable_nonvessel : allObjects.all (fun o => o == DamagedObject.vessel || computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, o, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 30a:9] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אם הזיקו, חייבין לשלם -/
theorem bor_liable_public_unlike_regel : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

end Daf_30a

namespace Daf_31b
open Talmud.Semantics.Liability

/-- [Bava Kamma 31b:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא מצינו בור שחייב בו את הכלים -/
theorem bor_exempt_for_vessels_31b : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 31b:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ושני חייב בנזקי שלישי -/
theorem bor_full_for_body_damage_31b : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 31b:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מאי טעמא? דהוה ליה בור -/
theorem bor_only_vessels_exempt_31b : (allObjects.all fun o => o == DamagedObject.vessel || computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, o, false⟩ == Payment.fullFromBest) = true ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ≠ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

end Daf_31b

namespace Daf_32b
open Talmud.Semantics.Liability

/-- [Bava Kamma 32b:2] (mishnah, kernel=Liability, app_votes=2/3, stmt_votes=2/3): המבקע ברשות הרבים -/
theorem adam_liable_in_both_domains_32b : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 32b:3] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): משום דשכיחי רבים -/
theorem adam_domain_independent_unlike_regel_32b : computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ behaviorallyDistinct TortCategory.adam TortCategory.regel = true := by decide +kernel

end Daf_32b

namespace Daf_33a
open Talmud.Semantics.Liability

/-- [Bava Kamma 33a:9] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מועד בתם משלם במותר נזק שלם, תם במועד משלם במותר חצי נזק -/
theorem muad_full_tam_half : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 33a:12] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): תם משלם חצי נזק, ומועד נזק שלם -/
theorem tam_half_muad_full_all_domains : (allDomains.all fun d => computePayment ⟨.keren, d, .tam, .animalOrProduce, false⟩ == Payment.halfFromBody) = true ∧ (allDomains.all fun d => computePayment ⟨.keren, d, .muad, .animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 33a:10] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): וכן שני אנשים שחבלו זה בזה – משלמין במותר נזק שלם -/
theorem adam_pays_full : computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 33a:11] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אף תם שחבל באדם -/
theorem akiva_tam_on_man_differs_from_standard : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ := by decide +kernel

end Daf_33a

namespace Daf_33b
open Talmud.Semantics.Liability

/-- [Bava Kamma 33b:12] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לפי שאין משתלם אלא מגופו -/
theorem tam_pays_half_from_body : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

/-- [Bava Kamma 33b:13] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לפי שאין משתלם אלא מן העלייה -/
theorem muad_pays_full_from_best : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 33b:23] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לפי שאין משלם אלא מגופו -/
theorem tam_always_half_from_body : allDomains.all (fun d => allObjects.all (fun o => computePayment ⟨.keren, d, .tam, o, false⟩ == .halfFromBody)) = true := by decide +kernel

end Daf_33b

namespace Daf_34b
open Talmud.Semantics.Liability

/-- [Bava Kamma 34b:16] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): והוא שהדליק את הגדיש בשבת – פטור, מפני שהוא מתחייב בנפשו -/
theorem fire_shabbat_capital_exempt : computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, true⟩ = .exempt := by decide +kernel

/-- [Bava Kamma 34b:16] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): והוא שחבל באביו ואמו – פטור -/
theorem capital_offense_always_exempt : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = .exempt := by intro c h; simp [computePayment, h]

/-- [Bava Kamma 34b:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): וכי מועד למה יוצא – להחמיר עליו או להקל עליו -/
theorem muad_stricter_than_tam : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

end Daf_34b

namespace Daf_35a
open Talmud.Semantics.Liability

/-- [Bava Kamma 35a:11] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=3/3): מפני שנדון בנפשו -/
theorem capital_exempts_all_cases : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Bava Kamma 35a:12] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): כיון דבמזיד נדון בנפשו -/
theorem adam_capital_vs_noncapital : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 35a:9] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): מכה אדם ומכה בהמה -/
theorem adam_keren_behaviorally_distinct : behaviorallyDistinct TortCategory.adam TortCategory.keren = true := by decide +kernel

end Daf_35a

namespace Daf_36a
open Talmud.Semantics.Liability

/-- [Bava Kamma 36a:4] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=2/3): סוף סוף, דמי תורא מעליא בעי לשלומי -/
theorem muad_keren_pays_full_from_best : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 36a:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): סיפא בתמין, ורישא במועדין -/
theorem tam_and_muad_keren_payments_differ : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

/-- [Bava Kamma 36a:3] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): הכא במאי עסקינן – במועדין -/
theorem muad_keren_full_in_every_domain : allDomains.all (fun d => computePayment ⟨TortCategory.keren, d, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.Liability

/-- [Bava Kamma 36b:6] (beraita, kernel=Liability, app_votes=2/3, stmt_votes=2/3): שור שוה מאתים שנגח שור שוה מאתים -/
theorem keren_tam_pays_half_from_body : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 36b:7] (beraita, kernel=Liability, app_votes=2/3, stmt_votes=1/3): חזר ונגח שור אחר שוה מאתים -/
theorem repeat_keren_tam_still_half_not_full : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.fullFromBest := by decide +kernel

end Daf_36b

namespace Daf_37a
open Talmud.Semantics.Liability

/-- [Bava Kamma 37a:4] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): את שהוא מועד לו – משלם נזק שלם, ואת שאינו מועד לו – משלם חצי נזק -/
theorem keren_muad_full_tam_half : ∀ (d : Domain) (o : DamagedObject), computePayment ⟨.keren, d, .muad, o, false⟩ = .fullFromBest ∧ computePayment ⟨.keren, d, .tam, o, false⟩ = .halfFromBody := by intro d o; cases d <;> cases o <;> decide +kernel

/-- [Bava Kamma 37a:8] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הא סתמא הוי מועד -/
theorem stam_status_changes_payment : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ ≠ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ := by decide +kernel

/-- [Bava Kamma 37a:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): לשבתות – משלם נזק שלם -/
theorem yehuda_shabbat_full_weekday_half : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.Liability

/-- [Bava Kamma 37b:17] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): רעהו הוא דתם משלם חצי נזק -/
theorem tam_keren_pays_half : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 37b:9] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): נעשה מועד לשופרות -/
theorem muad_keren_pays_full : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 37b:12] (mishnah, kernel=Liability, app_votes=2/3, stmt_votes=1/3): בין תם בין מועד, משלם נזק שלם -/
theorem tam_muad_distinct_for_keren : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ ≠ computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩ := by decide +kernel

end Daf_37b

namespace Daf_38b
open Talmud.Semantics.Liability

/-- [Bava Kamma 38b:8] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): תם משלם חצי נזק, ומועד משלם נזק שלם -/
theorem keren_tam_half_muad_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 38b:9] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בין תם בין מועד משלם נזק שלם -/
theorem meir_differs_from_standard_tam : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_38b

namespace Daf_39a
open Talmud.Semantics.Liability

/-- [Bava Kamma 39a:3] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שור של פקח שנגח שור של חרש שוטה וקטן – חייב -/
theorem pikeach_tam_ox_pays_half_from_body : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 39a:7] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=2/3): אלמא מעמידין להם אפוטרופוס לתם -/
theorem tam_and_muad_payments_differ : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

/-- [Bava Kamma 39a:8] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=3/3): ומשוינן להו מועד -/
theorem muad_ox_pays_full_from_best : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_39a

namespace Daf_39b
open Talmud.Semantics.Liability

/-- [Bava Kamma 39b:8] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שור חרש שוטה וקטן שנגח – רבי יעקב משלם חצי נזק -/
theorem keren_tam_pays_half_everywhere : ∀ d ∈ allDomains, ∀ o ∈ allObjects, computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 39b:10] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אי בתם – פשיטא, דכולי עלמא נמי חצי נזק הוא דמשלם -/
theorem tam_everyone_agrees_half_damages : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 39b:10] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ואי דלא עבדי ליה שמירה – כוליה נזק בעי שלומי -/
theorem muad_unguarded_pays_full_not_half : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ ≠ Payment.halfFromBody := by decide +kernel

end Daf_39b

namespace Daf_40a
open Talmud.Semantics.Liability

/-- [Bava Kamma 40a:20] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בעלים משלמין חצי נזק -/
theorem tam_keren_owner_pays_half_body : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 40a:5] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אפוטרופסים משלמין מן העלייה -/
theorem muad_keren_pays_full_from_best : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 40a:25] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פלגא נזקא בעית שלומי -/
theorem tam_versus_muad_differ_and_capital_exempts : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_40a

namespace Daf_40b
open Talmud.Semantics.Liability

/-- [Bava Kamma 40b:9] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בעלים משלמין חצי נזק, ושואל פטור מכלום -/
theorem keren_tam_half_muad_full : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 40b:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ואפילו למאן דאמר פלגא נזקא ממונא -/
theorem tam_keren_half_is_monetary_everywhere : (allDomains.all fun d => allObjects.all fun o => computePayment ⟨.keren, d, .tam, o, false⟩ == .halfFromBody) = true := by decide +kernel

/-- [Bava Kamma 40b:12] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לאו כל כמינך דמייעדת ליה לתוראי -/
theorem tam_and_muad_keren_differ : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ := by decide +kernel

end Daf_40b

namespace Daf_41b
open Talmud.Semantics.Liability

/-- [Bava Kamma 41b:10] (machloket, kernel=Liability, app_votes=2/3, stmt_votes=1/3): הביאהו לבית דין, וישלם לך -/
theorem keren_tam_pays_from_body : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 41b:11] (memra, kernel=Liability, app_votes=2/3, stmt_votes=1/3): אין דיני אלא כשהמית את האדם על פי עד אחד -/
theorem capital_keren_exempt_from_payment : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 41b:11] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): כך אני בעיניך, שדיני בזה שחייב מיתה -/
theorem capital_keren_exempt_all_cases : (allDomains.all fun d => allStatuses.all fun s => allObjects.all fun o => computePayment ⟨.keren, d, s, o, true⟩ == Payment.exempt) = true := by decide +kernel

end Daf_41b

namespace Daf_42b
open Talmud.Semantics.Liability

/-- [Bava Kamma 42b:1] (kushya, kernel=Liability, app_votes=2/3, stmt_votes=1/3): עצמו אין משתלם אלא מגופו -/
theorem tam_keren_pays_half_from_body : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 42b:2] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): הואיל ובר קטלא הוא -/
theorem capital_case_always_exempt : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Bava Kamma 42b:11] (machloket, kernel=Liability, app_votes=2/3, stmt_votes=1/3): נחלק בו בין תם למועד -/
theorem keren_tam_muad_differ : computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

end Daf_42b

namespace Daf_43b
open Talmud.Semantics.Liability

/-- [Bava Kamma 43b:9] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): כגון שהצית בגופו של עבד, דקם ליה בדרבה מיניה -/
theorem esh_capital_exempt_else_full : computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, true⟩ = .exempt ∧ computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 43b:10] (beraita, kernel=Liability, app_votes=2/3, stmt_votes=1/3): חומר באש מבבור -/
theorem esh_stricter_than_bor : behaviorallyDistinct .esh .bor = true ∧ computePayment ⟨.bor, .victimDomain, .tam, .vessel, false⟩ = .exempt ∧ computePayment ⟨.esh, .victimDomain, .tam, .vessel, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 43b:10] (beraita, kernel=Liability, app_votes=2/3, stmt_votes=1/3): שהאש מועדת לאכול -/
theorem esh_profile_vs_bor : (profileOf .esh).propensityFromStart = true ∧ (profileOf .esh).needsExternalForce = true ∧ (profileOf .bor).movesToDamage = false := by decide +kernel

end Daf_43b

namespace Daf_44a
open Talmud.Semantics.Liability

/-- [Bava Kamma 44a:12] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בר קטלא הוא -/
theorem muad_keren_capital_exempt : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 44a:11] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הא תם הוא -/
theorem tam_keren_differs_from_muad : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 44a:10] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פטור מזה ומזה -/
theorem rav_capital_keren_exempt_tam_and_muad : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_44a

namespace Daf_44b
open Talmud.Semantics.Liability

/-- [Bava Kamma 44b:22] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ותם – משלם חצי נזק -/
theorem tam_pays_half_damage : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 44b:22] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מועד – משלם נזק שלם -/
theorem muad_pays_full_damage : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 44b:22] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מועד – משלם נזק שלם, ותם – משלם חצי נזק -/
theorem tam_muad_split_all_domains_objects : allDomains.all (fun d => allObjects.all (fun o => (computePayment ⟨TortCategory.keren, d, WarningStatus.tam, o, false⟩ == Payment.halfFromBody) && (computePayment ⟨TortCategory.keren, d, WarningStatus.muad, o, false⟩ == Payment.fullFromBest))) = true := by decide +kernel

end Daf_44b

namespace Daf_46a
open Talmud.Semantics.Liability

/-- [Bava Kamma 46a:1] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אבל מועד לגמרי – לא משכחת ביה צד תמות כלל. -/
theorem keren_muad_never_half : (allDomains.all fun d => allObjects.all fun o => computePayment ⟨.keren, d, .muad, o, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 46a:7] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משלם חצי נזק לפרה -/
theorem keren_tam_pays_half : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

/-- [Bava Kamma 46a:8] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משתלם חצי נזק מן הפרה -/
theorem keren_tam_half_all_domains : (allDomains.all fun d => allObjects.all fun o => computePayment ⟨.keren, d, .tam, o, false⟩ == Payment.halfFromBody) = true := by decide +kernel

end Daf_46a

namespace Daf_46b
open Talmud.Semantics.MetaRules

/-- [Bava Kamma 46b:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): זיל בתר רובא, ורובא דאינשי לרדיא הוא דזבני -/
theorem rav_follow_rov_nonfixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Bava Kamma 46b:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): כי אזלינן בתר רובא – באיסורא -/
theorem rov_decides_when_not_kavua : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_46b

namespace Daf_48a
open Talmud.Semantics.Liability

/-- [Bava Kamma 48a:2] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=2/3): ושן ברשות הניזק חייבת -/
theorem shen_victim_liable_public_exempt : computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt := by decide +kernel

/-- [Bava Kamma 48a:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא משלמא אלא חצי נזק -/
theorem keren_public_pays_half : computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody ∧ computePayment ⟨.keren, .publicDomain, .tam, .animalOrProduce, false⟩ ≠ .fullFromBest := by decide +kernel

/-- [Bava Kamma 48a:14] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא מצינו בור שחייב בו את הכלים -/
theorem bor_exempt_for_vessels_only : computePayment ⟨.bor, .victimDomain, .tam, .vessel, false⟩ = .exempt ∧ computePayment ⟨.bor, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

end Daf_48a

namespace Daf_48b
open Talmud.Semantics.Liability

/-- [Bava Kamma 48b:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא מצינו בור שחייב בו את הכלים -/
theorem bor_vessels_exempt_not_other : computePayment ⟨.bor, .publicDomain, .tam, .vessel, false⟩ = .exempt ∧ computePayment ⟨.bor, .victimDomain, .muad, .vessel, false⟩ = .exempt ∧ computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 48b:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): במועד ליפול על בני אדם בבורות עסקינן -/
theorem muad_full_tam_half : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

/-- [Bava Kamma 48b:6] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אי הכי, בר קטלא הוא -/
theorem capital_offense_exempts_payment : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, true⟩ = .exempt ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ ≠ .exempt := by decide +kernel

end Daf_48b

namespace Daf_49b
open Talmud.Semantics.Liability

/-- [Bava Kamma 49b:15] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): החופר בור ברשות היחיד ופתחו לרשות הרבים -/
theorem bk49b_mishnah_bor_victim_domain_liable : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 49b:17] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כולי עלמא לא פליגי דמיחייב -/
theorem bk49b_rabba_bor_public_domain_liable : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 49b:16] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): זהו בור האמור בתורה -/
theorem bk49b_bor_liability_independent_of_domain : allDomains.all (fun d => allStatuses.all (fun s => computePayment ⟨TortCategory.bor, d, s, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest)) = true := by decide +kernel

end Daf_49b

namespace Daf_50a
open Talmud.Semantics.Liability

/-- [Bava Kamma 50a:5] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): רבי ישמעאל סבר: בור ברשות הרבים נמי חייב -/
theorem yishmael_bor_public_full : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 50a:4] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בבור ברשות היחיד – כולי עלמא לא פליגי דמחייב -/
theorem rav_yosef_bor_private_all_liable : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.muad, DamagedObject.hiddenItem, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 50a:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אם על פתיחה חייב, על כרייה לא כל שכן -/
theorem bor_payment_domain_independent : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ := by decide +kernel

end Daf_50a

namespace Daf_52a
open Talmud.Semantics.Liability

/-- [Bava Kamma 52a:8] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): חייב על הבהמה, ופטור על הכלים -/
theorem bor_animal_liable_vessels_exempt : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 52a:6] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא כסהו כראוי, ונפל לתוכו שור או חמור, ומת – חייב -/
theorem bor_uncovered_animal_liable_all_domains : (allDomains.all fun d => computePayment ⟨TortCategory.bor, d, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 52a:8] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): נפל לתוכו שור וכליו – ונשתברו -/
theorem bor_unique_vessel_exemption_profile : (profileOf TortCategory.bor).exemptForVessels = true ∧ (propertyTorts.all fun a => a == TortCategory.bor || (profileOf a).exemptForVessels == false) = true := by decide +kernel

end Daf_52a

namespace Daf_53a
open Talmud.Semantics.Liability

/-- [Bava Kamma 53a:9] (beraita, kernel=Liability, app_votes=2/3, stmt_votes=1/3): נפל לפניו מקול הכרייה – חייב -/
theorem bor_animal_fall_liable_all : (allDomains.all fun d => allStatuses.all fun s => computePayment ⟨TortCategory.bor, d, s, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

/-- [Bava Kamma 53a:5] (kushya, kernel=Liability, app_votes=2/3, stmt_votes=1/3): בבור – בין לפניו בין לאחריו, חייב -/
theorem bor_liable_public_unlike_shen : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

end Daf_53a

namespace Daf_53b
open Talmud.Semantics.Liability

/-- [Bava Kamma 53b:14] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ונפל שמה שור או חמור -/
theorem bor_exempt_vessels_liable_animals : computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 53b:7] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אדם ושור חייבין, ובור פטור -/
theorem vessels_adam_shor_liable_bor_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ≠ Payment.exempt ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ≠ Payment.exempt ∧ computePayment ⟨TortCategory.bor, Domain.publicDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 53b:4] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): אביי אמר: חצי נזק, רבינא אמר: כוליה נזק -/
theorem keren_tam_half_muad_full : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_53b

namespace Daf_54a
open Talmud.Semantics.Liability

/-- [Bava Kamma 54a:7] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בין לרבנן דקא ממעטי להו לכלים -/
theorem bor_rabbanan_vessel_differs_from_animal : computePayment ⟨.bor, .publicDomain, .tam, .vessel, false⟩ = .exempt ∧ computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 54a:13] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): נפל לתוכו שור חרש שוטה וקטן -/
theorem bor_ox_full_payment : computePayment ⟨.bor, .publicDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 54a:11] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולא כלים -/
theorem bor_vessel_always_exempt : ∀ (d : Domain) (s : WarningStatus), computePayment ⟨.bor, d, s, .vessel, false⟩ = .exempt := by intro d s; cases d <;> cases s <;> decide +kernel

end Daf_54a

namespace Daf_55a
open Talmud.Semantics.Mitzvot

/-- [Bava Kamma 55a:12] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): המרביע שני מינים שבים – לוקה -/
theorem kilayim_breeding_lashes_binds_men_and_women : (({ polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec).penalty = .lashes) ∧ mitzvahObligates ({ polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true ∧ mitzvahObligates ({ polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true := by decide +kernel

/-- [Bava Kamma 55a:15] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): ארץ מקום חיובא, חוצה לארץ לא מקום חיובא -/
theorem land_is_place_of_liability_not_outside : mitzvahObligates ({ polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } : ObligationSubject) = true ∧ mitzvahObligates ({ polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = false := by decide +kernel

end Daf_55a

namespace Daf_55b
open Talmud.Semantics.Liability

/-- [Bava Kamma 55b:10] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ארבעה דברים התורה מיעטה בשמירתן, ואלו הן: בור, ואש, שן, ורגל -/
theorem four_limited_guard_torts_pairwise_distinct : ([TortCategory.bor, TortCategory.esh, TortCategory.shen, TortCategory.regel].all fun a => [TortCategory.bor, TortCategory.esh, TortCategory.shen, TortCategory.regel].all fun b => a == b || hasUniqueFeatureAgainst a b) = true := by decide +kernel

/-- [Bava Kamma 55b:8] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אחד תם ואחד מועד, חייב -/
theorem meir_tam_and_muad_both_liable : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ Payment.exempt ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ ≠ Payment.exempt := by decide +kernel

/-- [Bava Kamma 55b:18] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): וקא משמע לן דשן ורגל – דמועדין הוא -/
theorem shen_regel_always_muad_full_in_victim_domain : (allStatuses.all fun s => computePayment ⟨TortCategory.shen, Domain.victimDomain, s, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest && computePayment ⟨TortCategory.regel, Domain.victimDomain, s, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

end Daf_55b

namespace Daf_56a
open Talmud.Semantics.Liability

/-- [Bava Kamma 56a:3] (memra, kernel=Liability, app_votes=3/3, stmt_votes=2/3): טמון אתמר, משום דשויה טמון באש -/
theorem esh_hidden_item_exempt_but_ordinary_liable : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 56a:2] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אילימא דמטיא ליה ברוח מצויה, בדיני אדם נמי נחייב -/
theorem esh_ordinary_object_liable_human_court : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 56a:21] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ויצתה והזיקה – חייב -/
theorem esh_non_hidden_always_full_payment : (allDomains.all fun d => allStatuses.all fun s => computePayment ⟨TortCategory.esh, d, s, DamagedObject.animalOrProduce, false⟩ == Payment.fullFromBest) = true := by decide +kernel

end Daf_56a

namespace Daf_58b
open Talmud.Semantics.Liability

/-- [Bava Kamma 58b:4] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מבעי ליה לאפוקי רשות הרבים -/
theorem shen_public_exempt_victim_full : computePayment ⟨.shen, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt ∧ computePayment ⟨.shen, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 58b:7] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מיטב שדהו ומיטב כרמו ישלם -/
theorem shen_victim_domain_full_from_best : ∀ (s : WarningStatus) (o : DamagedObject), computePayment ⟨.shen, .victimDomain, s, o, false⟩ = .fullFromBest := by intro s o; cases s <;> cases o <;> rfl

/-- [Bava Kamma 58b:6] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לאפוקי רשות הרבים מנלן -/
theorem shen_regel_public_domain_exempt : ∀ (s : WarningStatus) (o : DamagedObject), computePayment ⟨.shen, .publicDomain, s, o, false⟩ = .exempt ∧ computePayment ⟨.regel, .publicDomain, s, o, false⟩ = .exempt := by intro s o; cases s <;> cases o <;> exact ⟨rfl, rfl⟩

end Daf_58b

namespace Daf_59a
open Talmud.Semantics.Liability

/-- [Bava Kamma 59a:6] (mishnah, kernel=Liability, app_votes=2/3, stmt_votes=1/3): מיטב שדהו ומיטב כרמו ישלם -/
theorem shen_victim_domain_pays_best : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.shen, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 59a:6] (machloket, kernel=Liability, app_votes=2/3, stmt_votes=1/3): לא בא הכתוב אלא לגבות לניזקין מן העידית -/
theorem best_payment_shen_vs_keren_tam : computePayment ⟨TortCategory.shen, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ behaviorallyDistinct TortCategory.shen TortCategory.keren = true := by decide +kernel

end Daf_59a

namespace Daf_60a
open Talmud.Semantics.Liability

/-- [Bava Kamma 60a:8] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ואכלה עצים או אבנים או עפר -/
theorem esh_full_payment_for_ordinary_property : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 60a:12] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ולרבי יהודה דמחייב אנזקי טמון באש -/
theorem esh_hidden_item_exempt_per_rabbanan : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 60a:10] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): גדיש חייב רחמנא -/
theorem esh_full_liability_all_domains_statuses : ∀ d ∈ allDomains, ∀ s ∈ allStatuses, computePayment ⟨TortCategory.esh, d, s, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_60a

namespace Daf_60b
open Talmud.Semantics.Liability

/-- [Bava Kamma 60b:17] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=2/3): טמון באש קמיבעיא ליה -/
theorem esh_hidden_item_exempt_yehuda : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 60b:15] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אשו משום חציו -/
theorem esh_like_adam_payment_but_external_force : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ ∧ (profileOf TortCategory.esh).needsExternalForce = true ∧ (profileOf TortCategory.adam).needsExternalForce = false := by decide +kernel

/-- [Bava Kamma 60b:13] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שלם ישלם המבער את הבערה -/
theorem esh_pays_full_in_public_unlike_regel : computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.regel, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.exempt := by decide +kernel

end Daf_60b

namespace Daf_61a
open Talmud.Semantics.Liability

/-- [Bava Kamma 61a:1] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אלא למאן דאמר טמון באש קמיבעיא ליה -/
theorem esh_hidden_exempt_vs_visible_full : computePayment ⟨.esh, .victimDomain, .tam, .hiddenItem, false⟩ = .exempt ∧ computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 61a:2] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אלא למאן דאמר טמון באש קא מבעיא ליה -/
theorem esh_hidden_differs_from_bor_hidden : computePayment ⟨.esh, .victimDomain, .tam, .hiddenItem, false⟩ ≠ computePayment ⟨.bor, .victimDomain, .tam, .hiddenItem, false⟩ := by decide +kernel

end Daf_61a

namespace Daf_61b
open Talmud.Semantics.Liability

/-- [Bava Kamma 61b:13] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דרבי יהודה מחייב אטמון באש, ורבנן סברי לא מחייב -/
theorem esh_hidden_exempt_vs_visible_pays : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 61b:13] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ורבנן סברי לא מחייב -/
theorem esh_hidden_exempt_all_domains_statuses : (allDomains.all fun d => allStatuses.all fun s => computePayment ⟨TortCategory.esh, d, s, DamagedObject.hiddenItem, false⟩ == Payment.exempt) = true := by decide +kernel

/-- [Bava Kamma 61b:13] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): כלים שדרכן להטמין בגדיש, כגון מוריגין וכלי בקר -/
theorem esh_vessel_pays_unlike_bor : computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

end Daf_61b

namespace Daf_62a
open Talmud.Semantics.Liability

/-- [Bava Kamma 62a:1] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דברי הכל משלם כל מה שהיה בתוכו -/
theorem esh_victim_domain_pays_full : computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest ∧ computePayment ⟨.esh, .publicDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 62a:5] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דמחייב על נזקי טמון באש -/
theorem esh_hidden_item_exempt_vs_visible : computePayment ⟨.esh, .victimDomain, .tam, .hiddenItem, false⟩ = .exempt ∧ computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 62a:5] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דמחייב על נזקי טמון באש -/
theorem hidden_item_esh_differs_from_bor : computePayment ⟨.esh, .victimDomain, .tam, .hiddenItem, false⟩ = .exempt ∧ computePayment ⟨.bor, .victimDomain, .tam, .hiddenItem, false⟩ = .fullFromBest ∧ behaviorallyDistinct .esh .bor = true := by decide +kernel

end Daf_62a

namespace Daf_62b
open Talmud.Semantics.Liability

/-- [Bava Kamma 62b:1] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): גץ שיצא מתחת הפטיש והזיק – חייב -/
theorem spark_from_hammer_liable : computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.muad, DamagedObject.vessel, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 62b:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): בעל גמל חייב -/
theorem camel_owner_liable_esh : ∀ (d : Domain) (s : WarningStatus), computePayment ⟨TortCategory.esh, d, s, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by intro d s; cases d <;> cases s <;> rfl

/-- [Bava Kamma 62b:2] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הניח חנוני נרו מבחוץ – החנוני חייב -/
theorem shopkeeper_lamp_outside_liable : ∀ (o : DamagedObject), o ≠ DamagedObject.hiddenItem → computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.tam, o, false⟩ = Payment.fullFromBest := by intro o h; cases o <;> first | rfl | exact absurd rfl h

end Daf_62b

namespace Daf_69a
open Talmud.Semantics.Status

/-- [Bava Kamma 69a:17] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): דאית ליה לרבי יהודה ברירה -/
theorem yehudah_yesh_bereirah_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Bava Kamma 69a:17] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): ושמעינן ליה לרבי יהודה בעלמא דלית ליה ברירה -/
theorem ein_bereirah_fails_torah_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Bava Kamma 69a:17] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): לא סגיא דלא מתהפכא מתניתא -/
theorem yesh_ein_bereirah_differ_in_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah := by decide +kernel

end Daf_69a

namespace Daf_69b
open Talmud.Semantics.Status

/-- [Bava Kamma 69b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): ומיחל ושותה מיד, דברי רבי מאיר -/
theorem rmeir_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Bava Kamma 69b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרין -/
theorem bereirah_dispute_differs_in_torah_law : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah := by decide +kernel

/-- [Bava Kamma 69b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): והא רבי יוחנן לית ליה ברירה -/
theorem no_bereirah_fails_torah_but_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_69b

namespace Daf_71a
open Talmud.Semantics.Liability

/-- [Bava Kamma 71a:4] (machloket, kernel=Liability, app_votes=2/3, stmt_votes=2/3): מת ומשלם לית ליה -/
theorem capital_liability_exempts_all_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Bava Kamma 71a:11] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): דקם ליה בדרבה מיניה -/
theorem kim_lei_bederabbah_contrast : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

end Daf_71a

namespace Daf_87a
open Talmud.Semantics.Liability

/-- [Bava Kamma 87a:10] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): פטור מכולן, מפני שהוא נדון בנפשו -/
theorem capital_offense_exempts_all_torts_87a : [TortCategory.keren, TortCategory.shen, TortCategory.regel, TortCategory.bor, TortCategory.esh, TortCategory.adam].all (fun c => computePayment ⟨c, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, true⟩ == Payment.exempt) = true := by decide +kernel

/-- [Bava Kamma 87a:6] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): וחובל בחבירו ביום הכפורים -/
theorem yom_kippur_wound_liable_but_shabbat_exempt_87a : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 87a:5] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): זה חומר באדם מבשור -/
theorem adam_stricter_than_shor_87a : behaviorallyDistinct TortCategory.adam TortCategory.keren = true ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.keren, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.halfFromBody := by decide +kernel

end Daf_87a

namespace Daf_90b
open Talmud.Semantics.Liability

/-- [Bava Kamma 90b:21] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שור תם שהמית והזיק -/
theorem tam_killed_and_damaged_no_monetary : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, true⟩ = .exempt ∧ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = .halfFromBody := by decide +kernel

/-- [Bava Kamma 90b:22] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=2/3): מועד שהמית והזיק – דנין אותו דיני ממונות -/
theorem muad_monetary_when_not_capital : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Kamma 90b:22] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): קדמו ודנוהו דיני נפשות – אין חוזרין ודנין אותו דיני ממונות -/
theorem muad_capital_first_no_return_to_monetary : computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, true⟩ = .exempt ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, true⟩ ≠ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ := by decide +kernel

end Daf_90b

namespace Daf_112a
open Talmud.Semantics.Liability

/-- [Bava Kamma 112a:11] (memra, kernel=Liability, app_votes=2/3, stmt_votes=2/3): היתה פרה גנובה לו, וטבחה בשבת – חייב -/
theorem stolen_cow_shabbat_slaughter_liable : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 112a:11] (memra, kernel=Liability, app_votes=2/3, stmt_votes=2/3): היתה פרה שאולה לו, וטבחה בשבת – פטור -/
theorem borrowed_cow_shabbat_slaughter_exempt : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 112a:11] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): שכבר חייב בגניבה, קודם שיבא לידי איסור שבת -/
theorem simultaneity_distinguishes_shabbat_slaughter_cases : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ ≠ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ := by decide +kernel

end Daf_112a

namespace Daf_114a
open Talmud.Semantics.CivilLaw

/-- [Bava Kamma 114a:5] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אם נתייאשו הבעלים – הרי אלו שלו -/
theorem bk114a_rescuer_keeps_after_despair : mustReturnLostProperty YeiushShitta.abaye ⟨true, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, true, true, false⟩ = false := by decide +kernel

/-- [Bava Kamma 114a:11] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אם נתייאשו הבעלים – אין, סתמא – לא -/
theorem bk114a_no_despair_must_return : mustReturnLostProperty YeiushShitta.abaye ⟨true, true, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, true, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.abaye ⟨true, true, true, false⟩ ≠ mustReturnLostProperty YeiushShitta.abaye ⟨true, true, false, false⟩ := by decide +kernel

/-- [Bava Kamma 114a:12] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): כיון דאמרי מימר – מייאש -/
theorem bk114a_israelite_robber_despair_unmarked : mustReturnLostProperty YeiushShitta.abaye ⟨false, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, true, true, false⟩ = false := by decide +kernel

end Daf_114a

namespace Daf_117a
open Talmud.Semantics.Liability

/-- [Bava Kamma 117a:8] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): זרק חץ מתחילת ארבע לסוף ארבע, וקרע שיראין בהליכתו – פטור -/
theorem avin_arrow_capital_exempt : computePayment ⟨.adam, .publicDomain, .tam, .vessel, true⟩ = Payment.exempt := by decide +kernel

/-- [Bava Kamma 117a:9] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): משעת הגבהה קנייה, איחייב ליה ממון -/
theorem yirmiah_monetary_liability_before_capital : computePayment ⟨.adam, .publicDomain, .tam, .vessel, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Bava Kamma 117a:9] (machloket, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מתחייב בנפשו לא הוי עד שעת ניסוך -/
theorem avin_yirmiah_capital_flag_changes_payment : (allObjects.all fun o => computePayment ⟨.adam, .publicDomain, .tam, o, true⟩ != computePayment ⟨.adam, .publicDomain, .tam, o, false⟩) = true := by decide +kernel

end Daf_117a

namespace Daf_117b
open Talmud.Semantics.Liability

/-- [Bava Kamma 117b:11] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): שהרי מתחייב בנפשו -/
theorem rodef_capital_exempt_all : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Bava Kamma 117b:12] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דאסור להציל עצמו בממון חבירו -/
theorem nirdaf_bystander_vessels_liable_vs_rodef : computePayment ⟨.adam, .victimDomain, .tam, .vessel, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.adam, .victimDomain, .tam, .vessel, true⟩ = Payment.exempt := by decide +kernel

end Daf_117b

end Talmud.Semantics.Corpus.BavaKamma
