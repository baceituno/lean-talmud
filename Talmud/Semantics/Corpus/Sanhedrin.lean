import Talmud.Semantics.Liability
import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sanhedrin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 10 | Verified theorems: 28 -/

namespace Talmud.Semantics.Corpus.Sanhedrin

namespace Daf_19a
open Talmud.Semantics.Deontic

/-- [Sanhedrin 19a:1] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה לא תעשה ועשה -/
theorem aseh_does_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Sanhedrin 19a:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יבא עשה וידחה לא תעשה -/
theorem aseh_overrides_simple_lav_kushya : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_19a

namespace Daf_33a
open Talmud.Semantics.Authority

/-- [Sanhedrin 33a:4] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כאן שיש גדול הימנו בחכמה ובמנין -/
theorem sanhedrin_33a_greater_in_wisdom_and_number : (CourtRank.strictlyGreater (CourtRank.mk 3 5) (CourtRank.mk 2 4) = true) ∧ (CourtRank.strictlyGreater (CourtRank.mk 3 4) (CourtRank.mk 2 4) = false) := by decide +kernel

/-- [Sanhedrin 33a:4] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כאן שאין גדול הימנו בחכמה ובמנין -/
theorem sanhedrin_33a_repeal_requires_greater_court : (actionLawful RepealReading.rambam (CourtRank.mk 3 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 2 4) true true true false) CourtAction.permanentRepeal = true) ∧ (actionLawful RepealReading.rambam (CourtRank.mk 2 4) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 2 4) true true true false) CourtAction.permanentRepeal = false) := by decide +kernel

end Daf_33a

namespace Daf_46a
open Talmud.Semantics.Authority

/-- [Sanhedrin 46a:12] (beraita, kernel=Authority, app_votes=2/3, stmt_votes=1/3): אלא שהשעה צריכה לכך -/
theorem hora_at_sha_ah_torah_lawful : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → actionLawful r c n CourtAction.emergencySuspension = true := by intro r c n h; simp [actionLawful, h]

/-- [Sanhedrin 46a:11] (beraita, kernel=Authority, app_votes=2/3, stmt_votes=1/3): ולא לעבור על דברי תורה -/
theorem no_permanent_repeal_of_torah : ∀ (r : RepealReading) (c : CourtRank) (n : HalakhicNorm), n.source = NormSource.torah → actionLawful r c n CourtAction.permanentRepeal = false := by intro r c n h; simp [actionLawful, h]

/-- [Sanhedrin 46a:11] (beraita, kernel=Authority, app_votes=2/3, stmt_votes=1/3): אלא כדי לעשות סייג לתורה -/
theorem fence_entrenched_but_bypassable : actionLawful RepealReading.strictEntrenchment ⟨1, 1⟩ ({ source := NormSource.rabbinicGezeirah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ⟨1, 1⟩ ({ source := NormSource.rabbinicGezeirah, enactingCourt := ⟨5, 71⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

end Daf_46a

namespace Daf_53a
open Talmud.Semantics.Deontic

/-- [Sanhedrin 53a:15] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חייב עליה משום אם ומשום אשת אב -/
theorem sanhedrin_53a_mother_and_fathers_wife_both_apply : prohibitionTakesEffect .chachamim .torahCapital .torahCapital .kolel = true ∧ prohibitionTakesEffect .rShimon .torahCapital .torahCapital .kolel = false := by decide +kernel

/-- [Sanhedrin 53a:15] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אינו חייב אלא משום האם בלבד -/
theorem sanhedrin_53a_rYehuda_only_mother_dispute : prohibitionTakesEffect .rYosi .torahCapital .torahCapital .kolel = false ∧ prohibitionTakesEffect .chachamim .torahCapital .torahCapital .kolel = true ∧ prohibitionTakesEffect .chachamim .torahCapital .torahCapital .plain = false := by decide +kernel

/-- [Sanhedrin 53a:16] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חייב משום אשת אב ומשום אשת איש -/
theorem sanhedrin_53a_fathers_wife_and_married_woman_simultaneous : prohibitionTakesEffect .rShimon .torahCapital .torahCapital .batAchat = true ∧ prohibitionTakesEffect .chachamim .torahCapital .torahCapital .batAchat = true ∧ prohibitionTakesEffect .rYosi .torahCapital .torahCapital .batAchat = true := by decide +kernel

end Daf_53a

namespace Daf_53b
open Talmud.Semantics.Deontic

/-- [Sanhedrin 53b:1] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): שניות מדברי סופרים -/
theorem sheniyot_rabbinic_below_torah : Severity.rabbinic.rank < Severity.torahSimple.rank ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.rabbinic LayerMechanism.plain = true := by decide +kernel

/-- [Sanhedrin 53b:13] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חייב עליה משום כלתו ומשום אשת איש -/
theorem kallato_and_eshet_ish_both_take_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true := by decide +kernel

/-- [Sanhedrin 53b:6] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אינו חייב אלא משום האם בלבד -/
theorem rYehuda_plain_second_prohibition_does_not_layer : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahCapital LayerMechanism.plain = false := by decide +kernel

end Daf_53b

namespace Daf_54a
open Talmud.Semantics.Deontic

/-- [Sanhedrin 54a:22] (mishnah, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חייב עליה משום אשת אב ומשום אשת איש -/
theorem eshet_av_and_eshet_ish_both_take_effect : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true := by decide +kernel

/-- [Sanhedrin 54a:21] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): ואי אתה מחייבו משום אשת איש -/
theorem rYehuda_no_second_liability_plain : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahCapital LayerMechanism.batAchat = true := by decide +kernel

/-- [Sanhedrin 54a:12] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): נכרי הבא על אביו – חייב שתים -/
theorem double_liability_mosif_shitta_split : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = false := by decide +kernel

end Daf_54a

namespace Daf_69a
open Talmud.Semantics.MetaRules

/-- [Sanhedrin 69a:11] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): זיל בתר רובא -/
theorem sanhedrin_69a_rov_follows_majority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Sanhedrin 69a:14] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אלא לאו משום דאמרינן זיל בתר רובא -/
theorem sanhedrin_69a_rov_not_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } ≠ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } := by decide +kernel

/-- [Sanhedrin 69a:14] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אלא לאו משום דאמרינן זיל בתר רובא -/
theorem sanhedrin_69a_nonfixed_rov_decides : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_69a

namespace Daf_72a
open Talmud.Semantics.Liability

/-- [Sanhedrin 72a:12] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): שהרי איסור גנבה ואיסור סקילה באין כאחד -/
theorem capital_simultaneous_exempt : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; unfold computePayment; simp [h]

/-- [Sanhedrin 72a:3] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=2/3): היה בא במחתרת ושבר את החבית, אם יש לו דמים – חייב -/
theorem machteret_barrel_liable_unless_capital : computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.adam, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, true⟩ = Payment.exempt := by decide +kernel

/-- [Sanhedrin 72a:10] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): אדם מועד לעולם, בין בשוגג בין במזיד, בין באונס בין ברצון -/
theorem adam_always_full_without_capital : ∀ d s o, computePayment ⟨TortCategory.adam, d, s, o, false⟩ = Payment.fullFromBest := by intro d s o; simp [computePayment]

end Daf_72a

namespace Daf_79b
open Talmud.Semantics.Liability

/-- [Sanhedrin 79b:4] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): ואי בר קטלא הוא, מאי איצטריך למיפטריה ממון -/
theorem capital_exempts_money_adam : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Sanhedrin 79b:3] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לא תחלוק בו בין שוגג למזיד -/
theorem adam_noncapital_always_full : allDomains.all (fun d => allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.adam, d, s, o, false⟩ == Payment.fullFromBest))) = true := by decide +kernel

/-- [Sanhedrin 79b:5] (terutz, kernel=Liability, app_votes=3/3, stmt_votes=1/3): לאו בר קטלא הוא, ולאו בר ממונא הוא -/
theorem capital_exempts_all_categories : (propertyTorts ++ [TortCategory.adam]).all (fun k => allDomains.all (fun d => allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨k, d, s, o, true⟩ == Payment.exempt)))) = true := by decide +kernel

end Daf_79b

namespace Daf_81a
open Talmud.Semantics.Deontic

/-- [Sanhedrin 81a:2] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): נידון בחמורה -/
theorem sanhedrin_81a_more_severe_death_governs : Severity.rank Severity.torahKaret < Severity.rank Severity.torahCapital ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Sanhedrin 81a:12] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): נידון בזיקה ראשונה הבאה עליו -/
theorem sanhedrin_81a_ryosi_plain_later_does_not_attach : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.kolel = false := by decide +kernel

/-- [Sanhedrin 81a:14] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): מודה רבי יוסי באיסור מוסיף -/
theorem sanhedrin_81a_ryosi_concedes_issur_mosif : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = false := by decide +kernel

end Daf_81a

end Talmud.Semantics.Corpus.Sanhedrin
