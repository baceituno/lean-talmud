import Talmud.Semantics.Liability
import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.FamilyStatus
import Talmud.Semantics.CivilLaw
import Talmud.Semantics.EthicsAndNoahide

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sanhedrin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 25 | Verified theorems: 71 -/

namespace Talmud.Semantics.Corpus.Sanhedrin

namespace Daf_19a
open Talmud.Semantics.Deontic

/-- [Sanhedrin 19a:1] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה לא תעשה ועשה -/
theorem aseh_does_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Sanhedrin 19a:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): יבא עשה וידחה לא תעשה -/
theorem aseh_overrides_simple_lav_kushya : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_19a

namespace Daf_19b
open Talmud.Semantics.FamilyStatus

/-- [Sanhedrin 19b:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): והמקדש במלוה אינה מקודשת -/
theorem kiddushin_with_loan_void : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Sanhedrin 19b:8] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מלוה ופרוטה – דעתיה אמלוה, ודוד סבר: מלוה ופרוטה – דעתיה אפרוטה -/
theorem saul_david_loan_and_perutah : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Sanhedrin 19b:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מה קידושי מיכל לפלטי – בעבירה -/
theorem kiddushin_in_transgression_takes_effect : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

end Daf_19b

namespace Daf_21b
open Talmud.Semantics.Mitzvot

/-- [Sanhedrin 21b:8] (terutz, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): לעבור בלא תעשה על כל סוס וסוס -/
theorem king_horses_negative_binds_adult_not_minor : mitzvahObligates { polarity := .negative, domain := .kingshipAndWar, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := .negative, domain := .kingshipAndWar, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Sanhedrin 21b:19] (memra, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): מצוה לכתוב משלו -/
theorem write_own_torah_scroll_positive_not_timebound : mitzvahObligates { polarity := .positive, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := .positive, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Sanhedrin 21b:2] (kushya, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): דאורייתא הוא -/
theorem yichud_torah_negative_binds_men_and_women : mitzvahObligates { polarity := .negative, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true ∧ mitzvahObligates { polarity := .negative, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

end Daf_21b

namespace Daf_33a
open Talmud.Semantics.Authority

/-- [Sanhedrin 33a:4] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כאן שיש גדול הימנו בחכמה ובמנין -/
theorem sanhedrin_33a_greater_in_wisdom_and_number : (CourtRank.strictlyGreater (CourtRank.mk 3 5) (CourtRank.mk 2 4) = true) ∧ (CourtRank.strictlyGreater (CourtRank.mk 3 4) (CourtRank.mk 2 4) = false) := by decide +kernel

/-- [Sanhedrin 33a:4] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כאן שאין גדול הימנו בחכמה ובמנין -/
theorem sanhedrin_33a_repeal_requires_greater_court : (actionLawful RepealReading.rambam (CourtRank.mk 3 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 2 4) true true true false) CourtAction.permanentRepeal = true) ∧ (actionLawful RepealReading.rambam (CourtRank.mk 2 4) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 2 4) true true true false) CourtAction.permanentRepeal = false) := by decide +kernel

end Daf_33a

namespace Daf_36b
open Talmud.Semantics.CivilLaw

/-- [Sanhedrin 36b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): עשרה דברים יש בין דיני ממונות לדיני נפשות -/
theorem sanhedrin_36b_quorum_capital_vs_monetary : requiredJudges JudicialCase.capitalCase = 23 ∧ requiredJudges JudicialCase.monetaryStandard = 3 ∧ requiredJudges JudicialCase.monetaryStandard < requiredJudges JudicialCase.capitalCase := by decide +kernel

/-- [Sanhedrin 36b:12] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): וכותבין דברי מחייבין ודברי מזכין -/
theorem sanhedrin_36b_conviction_needs_two_majority : capitalConvictionValid 23 13 = true ∧ capitalConvictionValid 23 12 = false := by decide +kernel

/-- [Sanhedrin 36b:12] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): וכותבין דברי מחייבין ודברי מזכין -/
theorem sanhedrin_36b_unanimous_guilty_acquits : capitalConvictionValid 23 23 = false ∧ capitalConvictionValid 22 12 = false := by decide +kernel

end Daf_36b

namespace Daf_40a
open Talmud.Semantics.CivilLaw

/-- [Sanhedrin 40a:12] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שנים עשר מזכין ואחד עשר מחייבין – זכאי -/
theorem sanhedrin_40a_eleven_guilty_twelve_acquit : capitalConvictionValid 23 11 = false := by decide +kernel

/-- [Sanhedrin 40a:13] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שנים עשר מחייבין ואחד עשר מזכין -/
theorem sanhedrin_40a_twelve_guilty_not_enough : capitalConvictionValid 23 12 = false ∧ capitalConvictionValid 23 13 = true := by decide +kernel

/-- [Sanhedrin 40a:14] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שלשים וששה מזכין ושלשים וחמשה מחייבין – זכאי -/
theorem sanhedrin_40a_seventyone_panel_acquits : capitalConvictionValid 71 35 = false ∧ capitalConvictionValid 71 36 = false := by decide +kernel

/-- [Sanhedrin 40a:13] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שנים שנים, עד שבעים ואחד -/
theorem sanhedrin_40a_add_two_by_two_to_seventyone : requiredJudges JudicialCase.capitalCase + 2 * 24 = requiredJudges JudicialCase.tribeOrHighPriestOrFalseProphet := by decide +kernel

end Daf_40a

namespace Daf_42a
open Talmud.Semantics.CivilLaw

/-- [Sanhedrin 42a:13] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): כשם שאין מוסיפין על בית דין של שבעים ואחד -/
theorem sanhedrin_42a_yosei_courts_71_and_23 : requiredJudges JudicialCase.tribeOrHighPriestOrFalseProphet = 71 ∧ requiredJudges JudicialCase.capitalCase = 23 ∧ 23 < 71 := by decide +kernel

/-- [Sanhedrin 42a:13] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כך אין מוסיפין על בית דין של עשרים ושלשה -/
theorem sanhedrin_42a_court_of_23_fixed_majority : capitalConvictionValid 23 12 = false ∧ capitalConvictionValid 23 13 = true ∧ capitalConvictionValid 23 23 = false := by decide +kernel

end Daf_42a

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

namespace Daf_55a
open Talmud.Semantics.Mitzvot

/-- [Sanhedrin 55a:1] (mishnah, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): והאשה המביאה את הבהמה עליה -/
theorem bestiality_binds_man_and_woman : mitzvahObligates ({ polarity := MitzvahPolarity.negative, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.sekilah } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true ∧ mitzvahObligates ({ polarity := MitzvahPolarity.negative, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.sekilah } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true := by decide +kernel

/-- [Sanhedrin 55a:8] (kushya, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): בהמה מחייבי מיתות בית דין היא -/
theorem beit_din_death_outranks_karet : PenaltyGrade.karet.rank < PenaltyGrade.sekilah.rank := by decide +kernel

end Daf_55a

namespace Daf_56a
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 56a:24] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): שבע מצות נצטוו בני נח -/
theorem noahide_seven_laws_count : allNoahideLaws.length = 7 := by decide +kernel

/-- [Sanhedrin 56a:24] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): דינין, וברכת השם -/
theorem noahide_only_dinim_positive : allNoahideLaws.filter isPositiveNoahideLaw = [NoahideLaw.courtsOfJustice] := by decide +kernel

/-- [Sanhedrin 56a:14] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=3/3): לרבות את הגוים, שמוזהרין על ברכת השם כישראל -/
theorem noahide_blasphemy_prohibition_for_gentiles : NoahideLaw.blasphemy ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.blasphemy = false := by decide +kernel

end Daf_56a

namespace Daf_56b
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 56b:5] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): אלו הדינין -/
theorem vayetzav_dinin_only_positive_noahide : isPositiveNoahideLaw NoahideLaw.courtsOfJustice = true ∧ ∀ l ∈ allNoahideLaws, isPositiveNoahideLaw l = true → l = NoahideLaw.courtsOfJustice := by decide +kernel

/-- [Sanhedrin 56b:22] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): שבע מצות נצטוו בני נח -/
theorem seven_noahide_laws_single_positive : allNoahideLaws.length = 7 ∧ allNoahideLaws.filter isPositiveNoahideLaw = [NoahideLaw.courtsOfJustice] := by decide +kernel

/-- [Sanhedrin 56b:7] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ולא אבר מן החי -/
theorem ever_min_hachai_prohibition_among_seven : NoahideLaw.limbFromLivingAnimal ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.limbFromLivingAnimal = false := by decide +kernel

end Daf_56b

namespace Daf_57a
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 57a:13] (machloket, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): על שבע מצות בן נח נהרג -/
theorem rav_huna_seven_laws : allNoahideLaws.length = 7 ∧ (allNoahideLaws.filter isPositiveNoahideLaw).length = 1 := by decide +kernel

/-- [Sanhedrin 57a:8] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): על שלש מצות בן נח נהרג -/
theorem rav_yosef_three_laws_are_negative_noahide : ∀ l ∈ [NoahideLaw.forbiddenRelations, NoahideLaw.murder, NoahideLaw.blasphemy], l ∈ allNoahideLaws ∧ isPositiveNoahideLaw l = false := by decide +kernel

/-- [Sanhedrin 57a:14] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ועל הגזל בן נח נהרג -/
theorem theft_noahide_but_not_in_rav_yosef_list : NoahideLaw.theft ∈ allNoahideLaws ∧ NoahideLaw.theft ∉ [NoahideLaw.forbiddenRelations, NoahideLaw.murder, NoahideLaw.blasphemy] := by decide +kernel

end Daf_57a

namespace Daf_57b
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 57b:8] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): ״בניו״ – לדין, ״ביתו״ – לצדקה -/
theorem courts_of_justice_only_positive_noahide : isPositiveNoahideLaw NoahideLaw.courtsOfJustice = true ∧ NoahideLaw.courtsOfJustice ∈ allNoahideLaws ∧ (∀ l ∈ allNoahideLaws, isPositiveNoahideLaw l = true → l = NoahideLaw.courtsOfJustice) := by decide +kernel

/-- [Sanhedrin 57b:11] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): לרבות את הגויים, שמוזהרין על העריות כישראל -/
theorem gentiles_warned_on_forbidden_relations : NoahideLaw.forbiddenRelations ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.forbiddenRelations = false := by decide +kernel

/-- [Sanhedrin 57b:3] (memra, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=1/3): אך את דמכם לנפשתיכם אדרש -/
theorem murder_is_prohibitive_noahide_law : NoahideLaw.murder ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.murder = false ∧ NoahideLaw.murder ≠ NoahideLaw.courtsOfJustice := by decide +kernel

end Daf_57b

namespace Daf_58b
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 58b:26] (terutz, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=1/3): קום עשה לא קא חשיב -/
theorem noahide_seven_only_dinim_positive : allNoahideLaws.length = 7 ∧ allNoahideLaws.filter isPositiveNoahideLaw = [NoahideLaw.courtsOfJustice] := by decide +kernel

/-- [Sanhedrin 58b:14] (memra, kernel=EthicsAndNoahide, app_votes=2/3, stmt_votes=1/3): בן נח שבא על אשתו שלא כדרכה -/
theorem noahide_forbidden_relations_counted_and_martyrdom : NoahideLaw.forbiddenRelations ∈ allNoahideLaws ∧ ∀ ctx : CoercionContext, evaluatePikuachNefesh CoercedTransgression.forbiddenRelations ctx = PikuachNefeshVerdict.giveLifeMartyrdom := by exact ⟨by decide +kernel, fun _ => rfl⟩

end Daf_58b

namespace Daf_59a
open Talmud.Semantics.EthicsAndNoahide

/-- [Sanhedrin 59a:1] (kushya, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=3/3): והא דינין קום עשה הוא, וקא חשיב? -/
theorem dinin_positive_yet_counted : isPositiveNoahideLaw NoahideLaw.courtsOfJustice = true ∧ NoahideLaw.courtsOfJustice ∈ allNoahideLaws := by decide +kernel

/-- [Sanhedrin 59a:1] (terutz, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=2/3): קום עשה ושב אל תעשה נינהו. -/
theorem dinin_only_positive_among_seven : allNoahideLaws.filter isPositiveNoahideLaw = [NoahideLaw.courtsOfJustice] := by decide +kernel

/-- [Sanhedrin 59a:6] (beraita, kernel=EthicsAndNoahide, app_votes=3/3, stmt_votes=3/3): זה אבר מן החי -/
theorem ever_min_hachai_counted_prohibition : NoahideLaw.limbFromLivingAnimal ∈ allNoahideLaws ∧ isPositiveNoahideLaw NoahideLaw.limbFromLivingAnimal = false := by decide +kernel

end Daf_59a

namespace Daf_60b
open Talmud.Semantics.Mitzvot

/-- [Sanhedrin 60b:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אחד העובד, ואחד המזבח, ואחד המקטר -/
theorem avodah_zarah_worship_negative_sekilah_binds_adult_not_minor : mitzvahObligates ({ polarity := .negative, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .sekilah } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true ∧ mitzvahObligates ({ polarity := .negative, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .sekilah } : MitzvahSpec) ({ isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = false := by decide +kernel

/-- [Sanhedrin 60b:2] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אבל המגפף, והמנשק, והמכבד -/
theorem hugging_idol_only_lav_lighter_than_worship : mitzvahObligates ({ polarity := .negative, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } : ObligationSubject) = true ∧ PenaltyGrade.rank PenaltyGrade.lashes < PenaltyGrade.rank PenaltyGrade.sekilah := by decide +kernel

/-- [Sanhedrin 60b:16] (kushya, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): זובח קדשים בחוץ כרת הוא -/
theorem karet_below_stoning_above_lashes : PenaltyGrade.rank PenaltyGrade.lashes < PenaltyGrade.rank PenaltyGrade.karet ∧ PenaltyGrade.rank PenaltyGrade.karet < PenaltyGrade.rank PenaltyGrade.sekilah := by decide +kernel

end Daf_60b

namespace Daf_69a
open Talmud.Semantics.MetaRules

/-- [Sanhedrin 69a:11] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): זיל בתר רובא -/
theorem sanhedrin_69a_rov_follows_majority : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Sanhedrin 69a:14] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אלא לאו משום דאמרינן זיל בתר רובא -/
theorem sanhedrin_69a_rov_not_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } ≠ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } := by decide +kernel

/-- [Sanhedrin 69a:14] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אלא לאו משום דאמרינן זיל בתר רובא -/
theorem sanhedrin_69a_nonfixed_rov_decides : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_69a

namespace Daf_71a
open Talmud.Semantics.CivilLaw

/-- [Sanhedrin 71a:22] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): מתרין בו בפני שלשה, ומלקין אותו -/
theorem ben_sorer_warning_three_judges : requiredJudges JudicialCase.monetaryStandard = 3 := by decide +kernel

/-- [Sanhedrin 71a:22] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): נדון בעשרים ושלשה -/
theorem ben_sorer_repeat_tried_by_23 : requiredJudges JudicialCase.capitalCase = 23 ∧ requiredJudges JudicialCase.monetaryStandard < requiredJudges JudicialCase.capitalCase := by decide +kernel

/-- [Sanhedrin 71a:22] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ואינו נסקל עד שיהו שם שלשה הראשונים -/
theorem ben_sorer_first_three_fit_within_23 : requiredJudges JudicialCase.monetaryStandard ≤ requiredJudges JudicialCase.capitalCase ∧ requiredJudges JudicialCase.capitalCase - requiredJudges JudicialCase.monetaryStandard = 20 := by decide +kernel

end Daf_71a

namespace Daf_71b
open Talmud.Semantics.CivilLaw

/-- [Sanhedrin 71b:4] (mishnah, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): חזר וקלקל, נידון בעשרים ושלשה -/
theorem ben_sorer_relapse_capital_court_23 : requiredJudges JudicialCase.capitalCase = 23 := by decide +kernel

/-- [Sanhedrin 71b:4] (mishnah, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): חזר וקלקל, נידון בעשרים ושלשה -/
theorem capital_court_23_conviction_threshold : capitalConvictionValid (requiredJudges JudicialCase.capitalCase) 13 = true ∧ capitalConvictionValid (requiredJudges JudicialCase.capitalCase) 12 = false := by decide +kernel

/-- [Sanhedrin 71b:2] (terutz, kernel=CivilLaw, app_votes=2/3, stmt_votes=2/3): מתרין בו בפני שנים, ומלקין אותו בפני שלשה -/
theorem lashes_court_of_three_less_than_capital : requiredJudges JudicialCase.monetaryStandard = 3 ∧ requiredJudges JudicialCase.monetaryStandard < requiredJudges JudicialCase.capitalCase := by decide +kernel

end Daf_71b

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
