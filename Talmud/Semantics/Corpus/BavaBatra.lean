import Talmud.Semantics.Liability
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.CivilLaw
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bava Batra.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 22 | Verified theorems: 62 -/

namespace Talmud.Semantics.Corpus.BavaBatra

namespace Daf_9b
open Talmud.Semantics.TempleAndPurity

/-- [Bava Batra 9b:2] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מנין למצורע בימי ספורו, שמטמא אדם -/
theorem metzora_av_transmits_to_person : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.terumahFood = TumahLevel.rishon := by decide +kernel

/-- [Bava Batra 9b:3] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): דהא הסיט נבילה – דמטמא בגדים, ואינו מטמא אדם -/
theorem person_not_defiled_by_rishon_but_food_is : transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni := by decide +kernel

/-- [Bava Batra 9b:4] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אלא שרץ דמטמא אדם – מנלן -/
theorem av_defiles_person_to_rishon_not_further : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah (transmitTumah TumahLevel.av PurityTarget.personOrVessel) PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_9b

namespace Daf_23b
open Talmud.Semantics.MetaRules

/-- [Bava Batra 23b:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב – הולכין אחר הרוב -/
theorem rov_beats_karov_chanina : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Bava Batra 23b:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): רוב וקרוב – הולכין אחר הרוב -/
theorem standardRov_follows_majority_nonfixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Bava Batra 23b:5] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ואף על גב דאיכא אחרינא דנפיש מיניה -/
theorem no_larger_alternative_rules_agree : ∀ c : EvidenceCase, c.isFixedPlace = false → c.majorityPermitted = c.nearestPermitted → permittedByEvidence EvidenceRule.standardRov c = permittedByEvidence EvidenceRule.karovPriority c := by intro c h1 h2; simp [permittedByEvidence, h1, h2]

end Daf_23b

namespace Daf_24a
open Talmud.Semantics.MetaRules

/-- [Bava Batra 24a:5] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רוב וקרוב הלך אחר הרוב -/
theorem rov_beats_karov_standard : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

/-- [Bava Batra 24a:2] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): דם שנמצא בפרוזדור – ספיקו טמא, שחזקתו מן המקור -/
theorem kavua_stringent_both_rules : permittedByEvidence EvidenceRule.standardRov ⟨true, true, true⟩ = false ∧ permittedByEvidence EvidenceRule.karovPriority ⟨true, true, true⟩ = false := by decide +kernel

/-- [Bava Batra 24a:9] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): כנגד עיר שרובה נכרים – אסירא -/
theorem rav_barrel_city_majority : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.standardRov ⟨false, false, true⟩ = false := by decide +kernel

end Daf_24a

namespace Daf_26a
open Talmud.Semantics.Liability

/-- [Bava Batra 26a:4] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מגץ היוצא מתחת הפטיש והזיק -/
theorem spark_from_hammer_full_payment : computePayment ⟨.esh, .victimDomain, .tam, .animalOrProduce, false⟩ = .fullFromBest := by decide +kernel

/-- [Bava Batra 26a:3] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מאי שנא מזורה ורוח מסייעתו -/
theorem only_esh_needs_external_force : propertyTorts.all (fun c => ((profileOf c).needsExternalForce == true) == (c == .esh)) = true := by decide +kernel

/-- [Bava Batra 26a:2] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): זיקא הוא דקא ממטי לה -/
theorem wind_borne_esh_liable_in_all_domains_unlike_regel : allDomains.all (fun d => computePayment ⟨.esh, d, .tam, .animalOrProduce, false⟩ == .fullFromBest) = true ∧ computePayment ⟨.regel, .publicDomain, .tam, .animalOrProduce, false⟩ = .exempt := by decide +kernel

end Daf_26a

namespace Daf_27b
open Talmud.Semantics.Status

/-- [Bava Batra 27b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): דמר סבר: יש ברירה, ומר סבר: אין ברירה -/
theorem bb27b_bereirah_dispute_torah_level : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Bava Batra 27b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): עד כאן לא פליגי -/
theorem bb27b_bereirah_rabbinic_level_split : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Bava Batra 27b:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): ומר סבר: אין ברירה -/
theorem bb27b_ein_bereirah_implies_yesh_bereirah : ∀ l : LawLevel, bereirahValid BereirahShitta.einBereirah l = true → bereirahValid BereirahShitta.yeshBereirah l = true := by intro l _; cases l <;> rfl

end Daf_27b

namespace Daf_42b
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 42b:1] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ונעשים שומרי שכר זה לזה -/
theorem partners_shomer_sachar_liable_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Batra 42b:1] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ונעשים שומרי שכר זה לזה -/
theorem partners_shomer_sachar_exempt_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Batra 42b:1] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): ונעשים שומרי שכר זה לזה -/
theorem shomer_sachar_stricter_than_chinam_on_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

end Daf_42b

namespace Daf_60b
open Talmud.Semantics.Authority

/-- [Bava Batra 60b:19] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין גוזרין גזרה על הצבור אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem unbearable_gezeirah_repealable_any_reading : ∀ r : RepealReading, actionLawful r ⟨0, 0⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := false, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true := by intro r; cases r <;> rfl

/-- [Bava Batra 60b:13] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem bearable_spread_gezeirah_reading_dispute : actionLawful .rambam ⟨9, 9⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨9, 9⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

/-- [Bava Batra 60b:13] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): שכבר נגזרה גזרה -/
theorem enacted_gezeirah_equal_court_no_repeal_but_bypass : actionLawful .rambam ⟨5, 5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false ∧ hasLawfulBypass .rambam ⟨5, 5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

end Daf_60b

namespace Daf_78a
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 78a:1] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): וכי תימא ביטול מקח לרבנן לית להו -/
theorem bitul_mekach_above_sixth : evaluateOnaah 600 800 = OnaahVerdict.voidableSale ∧ evaluateOnaah 600 400 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 78a:2] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כי אמור רבנן אונאה וביטול מקח -/
theorem exact_sixth_is_refund_not_void : evaluateOnaah 600 700 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 600 700 ≠ OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 78a:2] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): בכדי שאין הדעת טועה -/
theorem below_sixth_no_refund : evaluateOnaah 600 650 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 600 550 = OnaahVerdict.validNoRefund := by decide +kernel

end Daf_78a

namespace Daf_83b
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 83b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): מכר לו שוה חמש -/
theorem bb83b_five_for_six_voidable : evaluateOnaah 5 6 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 83b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אמר רב חסדא: מכר לו שוה חמש -/
theorem bb83b_worth_five_only_exact_price_avoids_fraud : ∀ p : Nat, p < 20 → (evaluateOnaah 5 p = OnaahVerdict.voidableSale ↔ p ≠ 5) := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 84a:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מוכר יכול לחזור בו, ולא לוקח -/
theorem bb84a_seller_cheated_one_sixth : evaluateOnaah 6 5 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 3 5 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 84a:1] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): לוקח יכול לחזור בו, ולא מוכר -/
theorem bb84a_onaah_symmetric_sixth : evaluateOnaah 6 7 = evaluateOnaah 6 5 ∧ evaluateOnaah 6 7 = OnaahVerdict.validRefundDifference := by decide +kernel

end Daf_84a

namespace Daf_90a
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 90a:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): אין מוסיפין על המדות יותר משתות -/
theorem bb90a_sixth_boundary_measures : evaluateOnaah 6 7 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 6 8 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 90a:6] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): דלא ליהוי ביטול מקח -/
theorem bb90a_below_sixth_not_bitul_mekach : evaluateOnaah 12 13 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 12 13 ≠ OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 90a:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): והמשתכר אל ישתכר יותר משתות -/
theorem bb90a_profit_sixth_limit : evaluateOnaah 600 700 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 600 701 = OnaahVerdict.voidableSale := by decide +kernel

end Daf_90a

namespace Daf_92b
open Talmud.Semantics.MetaRules

/-- [Bava Batra 92b:3] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): בתר רובא אזלינן, ורובא לרדיא זבני -/
theorem rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Bava Batra 92b:7] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): איתרע לה רובא -/
theorem rov_defeated_when_fixed : ∀ c : EvidenceCase, c.isFixedPlace = true → permittedByEvidence EvidenceRule.standardRov c = false := by intro c h; simp [permittedByEvidence, h]

/-- [Bava Batra 92b:3] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ורובא לרדיא זבני -/
theorem rov_beats_karov_distinction : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) ≠ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) := by decide +kernel

end Daf_92b

namespace Daf_93a
open Talmud.Semantics.MetaRules

/-- [Bava Batra 93a:8] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אבל בתר רובא – אזלינן -/
theorem rav_follows_rov_over_karov : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true := by decide +kernel

/-- [Bava Batra 93a:9] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל בתר רובא – לא אזלינן -/
theorem fixed_place_blocks_rov : ∀ r : EvidenceRule, permittedByEvidence r ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by intro r; cases r <;> decide

/-- [Bava Batra 93a:4] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הלך אחר רוב פרות -/
theorem rov_differs_from_karov_priority : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) ≠ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) := by decide +kernel

end Daf_93a

namespace Daf_95a
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 95a:3] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שתות – קנה, ומחזיר אונאה -/
theorem onaah_exact_sixth_refund : evaluateOnaah 60 70 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 60 50 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Batra 95a:3] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): יותר משתות – בטל מקח -/
theorem onaah_more_than_sixth_voidable : evaluateOnaah 60 71 = OnaahVerdict.voidableSale ∧ evaluateOnaah 60 49 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Batra 95a:5] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות לא ידיעה במנה, ומחיל איניש -/
theorem onaah_less_than_sixth_waived : evaluateOnaah 60 69 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 60 51 = OnaahVerdict.validNoRefund := by decide +kernel

end Daf_95a

namespace Daf_96b
open Talmud.Semantics.BerachotAndTefillah

/-- [Bava Batra 96b:3] (beraita, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): אחד שכר תמרים, ואחד שכר שעורים, ואחד שמרי יין -/
theorem beer_and_lees_shehakol : firstBlessingOf FoodBlessingCategory.meatFishDairyOther = FirstBeracha.shehakol := by decide +kernel

/-- [Bava Batra 96b:3] (machloket, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): שמרים שיש בהם טעם יין, מברך עליהן -/
theorem acherim_lees_with_wine_taste_hagefen : firstBlessingOf FoodBlessingCategory.grapeWine = FirstBeracha.hagefen := by decide +kernel

/-- [Bava Batra 96b:3] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): רבה ורב יוסף דאמרי תרוייהו: אין הלכה כאחרים -/
theorem halakha_not_like_acherim_lees : firstBlessingOf FoodBlessingCategory.meatFishDairyOther ≠ firstBlessingOf FoodBlessingCategory.grapeWine ∧ precedesInPriority FirstBeracha.hagefen FirstBeracha.shehakol = true := by decide +kernel

end Daf_96b

namespace Daf_106a
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 106a:1] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות – הגיעו -/
theorem less_than_sixth_no_refund : evaluateOnaah 600 550 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Batra 106a:2] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שתות – כפחות משתות -/
theorem exact_sixth_is_neither_less_nor_more : evaluateOnaah 600 700 ≠ OnaahVerdict.validNoRefund ∧ evaluateOnaah 600 700 ≠ OnaahVerdict.voidableSale ∧ evaluateOnaah 600 700 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Batra 106a:5] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): דאילו התם, בטל מקח -/
theorem more_than_sixth_voidable : evaluateOnaah 600 701 = OnaahVerdict.voidableSale := by decide +kernel

end Daf_106a

namespace Daf_106b
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 106b:2] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות -/
theorem bb106b_less_than_sixth_no_refund : evaluateOnaah 60 65 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Batra 106b:2] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): עד שתות -/
theorem bb106b_exactly_sixth_refund : evaluateOnaah 60 70 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Batra 106b:2] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות -/
theorem bb106b_strictly_within_sixth_all_prices : ∀ p : Nat, p < 70 → 50 < p → evaluateOnaah 60 p = OnaahVerdict.validNoRefund := by decide +kernel

end Daf_106b

namespace Daf_111a
open Talmud.Semantics.MetaRules

/-- [Bava Batra 111a:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין להיות כנדון -/
theorem dayo_strict_caps_at_source : ∀ b u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim b u = b := by intro b u; rfl

/-- [Bava Batra 111a:5] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): קל וחומר לשכינה – ארבעה עשר -/
theorem dayo_blocks_uncapped_kal_vachomer : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half ∧ kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Bava Batra 111a:4] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): ותנא קמא – לא דריש -/
theorem dayo_dispute_only_when_vacuous : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full ∧ (∀ b u : PenaltyTier, b ≠ PenaltyTier.half → kerenInVictimDomain DayoShitta.rTarfon b u = kerenInVictimDomain DayoShitta.chachamim b u) := by refine ⟨by decide +kernel, ?_⟩; intro b u h; cases b <;> first | exact absurd rfl h | rfl

end Daf_111a

namespace Daf_113b
open Talmud.Semantics.CivilLaw

/-- [Bava Batra 113b:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שלשה שנכנסו לבקר את החולה, רצו – כותבין, רצו – עושין דין -/
theorem three_visitors_suffice_for_monetary_court : requiredJudges JudicialCase.monetaryStandard ≤ 3 ∧ requiredJudges JudicialCase.monetaryStandard = 3 := by decide +kernel

/-- [Bava Batra 113b:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שנים – כותבין ואין עושין דין -/
theorem two_visitors_insufficient_for_monetary_court : ¬ (2 ≥ requiredJudges JudicialCase.monetaryStandard) := by decide +kernel

end Daf_113b

namespace Daf_120b
open Talmud.Semantics.Status

/-- [Bava Batra 120b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): חכם מתיר, ואין בעל מתיר -/
theorem hatarah_never_violates_bb120b : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Bava Batra 120b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעל מפר, ואין חכם מפר -/
theorem hafarah_prospective_bb120b : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Bava Batra 120b:8] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): חכם מתיר, ואין בעל מתיר. בעל מפר, ואין חכם מפר -/
theorem hatarah_hafarah_differ_bb120b : ¬ (violatesVow CancelMode.hatarah 2 1 = violatesVow CancelMode.hafarah 2 1) := by decide +kernel

end Daf_120b

namespace Daf_126b
open Talmud.Semantics.Status

/-- [Bava Batra 126b:4] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): שהתנה על מה שכתוב בתורה -/
theorem bb126b_condition_against_torah_invalid : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, false⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- [Bava Batra 126b:7] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זו מקודשת, ותנאו בטל -/
theorem bb126b_meir_condition_void_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, false⟩ false = true := by decide +kernel

/-- [Bava Batra 126b:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): בדבר של ממון – תנאו קיים -/
theorem bb126b_meir_yehudah_monetary_condition_contrast : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, false⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ false = false := by decide +kernel

end Daf_126b

namespace Daf_137b
open Talmud.Semantics.Status

/-- [Bava Batra 137b:5] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): החזירו – יצא, לא החזירו – לא יצא -/
theorem bb137b_gift_on_condition_return : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Bava Batra 137b:8] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): הקדישו והחזירו – הרי זה מוקדש ומוחזר -/
theorem bb137b_returned_gift_valid_both_shittas : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ true = true := by decide +kernel

end Daf_137b

end Talmud.Semantics.Corpus.BavaBatra
