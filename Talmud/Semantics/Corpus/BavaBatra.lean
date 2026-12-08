import Talmud.Semantics.Liability
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bava Batra.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 11 | Verified theorems: 32 -/

namespace Talmud.Semantics.Corpus.BavaBatra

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

namespace Daf_60b
open Talmud.Semantics.Authority

/-- [Bava Batra 60b:19] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין גוזרין גזרה על הצבור אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem unbearable_gezeirah_repealable_any_reading : ∀ r : RepealReading, actionLawful r ⟨0, 0⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := false, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true := by intro r; cases r <;> rfl

/-- [Bava Batra 60b:13] (machloket, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אלא אם כן רוב צבור יכולין לעמוד בה -/
theorem bearable_spread_gezeirah_reading_dispute : actionLawful .rambam ⟨9, 9⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = true ∧ actionLawful .strictEntrenchment ⟨9, 9⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false := by decide +kernel

/-- [Bava Batra 60b:13] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): שכבר נגזרה גזרה -/
theorem enacted_gezeirah_equal_court_no_repeal_but_bypass : actionLawful .rambam ⟨5, 5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) .permanentRepeal = false ∧ hasLawfulBypass .rambam ⟨5, 5⟩ ({ source := .rabbinicGezeirah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

end Daf_60b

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

namespace Daf_111a
open Talmud.Semantics.MetaRules

/-- [Bava Batra 111a:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין להיות כנדון -/
theorem dayo_strict_caps_at_source : ∀ b u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim b u = b := by intro b u; rfl

/-- [Bava Batra 111a:5] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): קל וחומר לשכינה – ארבעה עשר -/
theorem dayo_blocks_uncapped_kal_vachomer : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half ∧ kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Bava Batra 111a:4] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): ותנא קמא – לא דריש -/
theorem dayo_dispute_only_when_vacuous : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full ∧ (∀ b u : PenaltyTier, b ≠ PenaltyTier.half → kerenInVictimDomain DayoShitta.rTarfon b u = kerenInVictimDomain DayoShitta.chachamim b u) := by refine ⟨by decide +kernel, ?_⟩; intro b u h; cases b <;> first | exact absurd rfl h | rfl

end Daf_111a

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
