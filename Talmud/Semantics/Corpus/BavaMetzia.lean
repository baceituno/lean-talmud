import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.CivilLaw

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bava Metzia.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 46 | Verified theorems: 143 -/

namespace Talmud.Semantics.Corpus.BavaMetzia

namespace Daf_21a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 21a:9] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): כל שיש בו שינוי – חייב להכריז -/
theorem bm21a_yehudah_shinui_must_announce : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, false, false, false⟩ = true := by decide +kernel

/-- [Bava Metzia 21a:8] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מצא פירות מפוזרין, מעות מפוזרות -/
theorem bm21a_scattered_fruit_no_siman_abaye_rava : mustReturnLostProperty YeiushShitta.rava ⟨false, false, false, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.abaye ⟨false, false, false, false⟩ = true := by decide +kernel

/-- [Bava Metzia 21a:13] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): אפקורי מפקר להו -/
theorem bm21a_ukva_owner_aware_no_siman_exempt : mustReturnLostProperty YeiushShitta.abaye ⟨false, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, true, true, false⟩ = false := by decide +kernel

end Daf_21a

namespace Daf_23a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 23a:15] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אבל בדבר שיש בו סימן -/
theorem siman_item_must_announce_both_shittot : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true := by decide +kernel

/-- [Bava Metzia 23a:14] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מיאש ליה מינה -/
theorem despair_on_awareness_exempts_even_with_siman : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false := by decide +kernel

/-- [Bava Metzia 23a:15] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): הרי אלו שלו -/
theorem no_siman_owner_knew_finder_keeps_both_shittot : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false := by decide +kernel

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 23b:3] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): חייב להכריז -/
theorem fish_pieces_bitten_mark_must_announce : ∀ s : YeiushShitta, mustReturnLostProperty s ⟨true, false, false, false⟩ = true := by intro s; cases s <;> decide

/-- [Bava Metzia 23b:6] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): לאחר שנפתחו האוצרות -/
theorem after_treasuries_opened_no_mark_keeps : ∀ s : YeiushShitta, mustReturnLostProperty s ⟨false, true, true, false⟩ = false := by intro s; cases s <;> decide

/-- [Bava Metzia 23b:9] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): משום יאוש בעלים נגעו בה -/
theorem despair_after_knowing_cancels_return_with_mark : ∀ s : YeiushShitta, mustReturnLostProperty s ⟨true, true, true, false⟩ = false ∧ mustReturnLostProperty s ⟨true, true, false, false⟩ = true := by intro s; cases s <;> decide

end Daf_23b

namespace Daf_24a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 24a:14] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אם רוב גוים – אינו חייב להכריז -/
theorem majority_nonjewish_no_announcement : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, true⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, false, false, true⟩ = false := by decide +kernel

/-- [Bava Metzia 24a:14] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אם רוב ישראל – חייב להכריז -/
theorem majority_jewish_must_announce : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, false, false, false⟩ = true := by decide +kernel

/-- [Bava Metzia 24a:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מפני שהבעלים מתיאשין מהן -/
theorem owner_despair_exempts_return : mustReturnLostProperty YeiushShitta.rava ⟨true, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.abaye ⟨true, true, true, false⟩ = false := by decide +kernel

end Daf_24a

namespace Daf_24b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 24b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): בא ישראל ונתן בה סימן – מותרת בשתיה, למוצאה -/
theorem rav_assi_majority_gentile_siman_finder_keeps : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, true⟩ = false := by decide +kernel

/-- [Bava Metzia 24b:7] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): נעשה כצווח על ביתו שנפל ועל ספינתו שטבעה בים -/
theorem rav_nachman_siman_but_despair_no_return : mustReturnLostProperty YeiushShitta.rava ⟨true, true, true, false⟩ = false := by decide +kernel

/-- [Bava Metzia 24b:5] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): זיל אכריז -/
theorem rav_yehuda_nahar_biran_must_announce : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, false⟩ = true := by decide +kernel

end Daf_24b

namespace Daf_25a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 25a:1] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): הרי אלו חייב להכריז -/
theorem bm25a_marked_items_must_be_announced : ∀ s : YeiushShitta, mustReturnLostProperty s { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true := by intro s; cases s <;> decide

/-- [Bava Metzia 25a:9] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מצא מעות מפוזרות – הרי אלו שלו -/
theorem bm25a_scattered_coins_vs_towers_rava : mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = false ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true := by decide

/-- [Bava Metzia 25a:10] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מפוזרות קרי להו -/
theorem bm25a_unmarked_coins_abaye_rava_differ : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } ≠ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } := by decide

end Daf_25a

namespace Daf_25b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 25b:2] (beraita, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): כאבני בית קוליס – חייב להכריז -/
theorem bava_metzia_25b_siman_must_announce : mustReturnLostProperty YeiushShitta.abaye ⟨true, false, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, false, false, false⟩ = true := by decide +kernel

/-- [Bava Metzia 25b:3] (machloket, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): לפי שאין סימן למטבע -/
theorem bava_metzia_25b_coin_no_siman_abaye_rava : mustReturnLostProperty YeiushShitta.abaye ⟨false, false, false, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, false, false, false⟩ = false := by decide +kernel

/-- [Bava Metzia 25b:12] (kushya, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): אבידה מדעת היא -/
theorem bava_metzia_25b_aveidah_middaat_exempt : mustReturnLostProperty YeiushShitta.abaye ⟨false, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, true, true, false⟩ = false := by decide +kernel

end Daf_25b

namespace Daf_26a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 26a:12] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כגון שעשאו פונדק לשלשה נכרים -/
theorem bm26a_nonjewish_inn_no_return : mustReturnLostProperty YeiushShitta.abaye ⟨false, false, false, true⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨true, false, false, true⟩ = false := by decide +kernel

/-- [Bava Metzia 26a:13] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ההוא דנפל מיניה מיאש -/
theorem bm26a_owner_knew_despair_no_return : mustReturnLostProperty YeiushShitta.abaye ⟨false, true, true, false⟩ = false ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, true, true, false⟩ = false := by decide +kernel

/-- [Bava Metzia 26a:13] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מכדי איניש אחרינא לא הוה בהדי אלא הני -/
theorem bm26a_abaye_rava_unconscious_yeiush : mustReturnLostProperty YeiushShitta.abaye ⟨false, false, true, false⟩ = true ∧ mustReturnLostProperty YeiushShitta.rava ⟨false, false, true, false⟩ = false := by decide +kernel

end Daf_26a

namespace Daf_26b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 26b:1] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): ההוא דנפל מיניה לא מיאש -/
theorem fell_from_one_of_two_no_despair_abaye_returns : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = false := by decide +kernel

/-- [Bava Metzia 26b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): ההוא דנפל מיניה ודאי מיאש -/
theorem certain_despair_no_return_both_shittot : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := true, foundInMajorityNonJewishPublic := false } = false := by decide +kernel

/-- [Bava Metzia 26b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ההוא דנפל מיניה מיאש הוא -/
theorem coins_fell_owner_aware_exempt_both_shittot : mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = false ∧ mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := false, ownerKnewOfLossBeforeFound := true, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = false := by decide +kernel

end Daf_26b

namespace Daf_27a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 27a:3] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אף כל דבר שיש בו סימנין ויש לו תובעים חייב להכריז -/
theorem siman_item_must_be_announced : ∀ s : YeiushShitta, mustReturnLostProperty s { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true := by intro s; cases s <;> rfl

/-- [Bava Metzia 27a:10] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מה שמלה מיוחדת שיש בה סימנין ויש לה תובעין -/
theorem siman_obligation_independent_of_yeiush_shitta : ∀ d : Bool, mustReturnLostProperty YeiushShitta.abaye { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := d, foundInMajorityNonJewishPublic := false } = mustReturnLostProperty YeiushShitta.rava { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := d, foundInMajorityNonJewishPublic := false } := by intro d; cases d <;> rfl

end Daf_27a

namespace Daf_29a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 29a:2] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שומר אבידה, רבה אמר: כשומר חנם, רב יוסף אמר: כשומר שכר -/
theorem rabbah_ravYosef_finder_theft_loss : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 29a:3] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): רבי טרפון סבר: שרו ליה רבנן לאשתמושי בגוייהו, והוה ליה שואל עלייהו -/
theorem tarfon_akiva_ones_dispute : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 29a:7] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כמאן דאישתמש בגוייהו דמי וחייב באחריותן -/
theorem shoel_liable_theft_and_ones_not_wear : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false := by decide +kernel

end Daf_29a

namespace Daf_30a
open Talmud.Semantics.Deontic

/-- [Bava Metzia 30a:16] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ולא אתי עשה ודחי את לא תעשה ועשה -/
theorem bm30a_aseh_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Bava Metzia 30a:16] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): האי עשה והאי לא תעשה ועשה -/
theorem bm30a_simple_lav_overridden_but_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_30a

namespace Daf_32a
open Talmud.Semantics.Deontic

/-- [Bava Metzia 32a:15] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ולא אתי עשה ודחי את לא תעשה ועשה -/
theorem bm32a_aseh_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Bava Metzia 32a:16] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): קא משמע לן דלא לשמע ליה -/
theorem bm32a_simple_lav_overridden_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_32a

namespace Daf_33b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 33b:7] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שומר חנם נשבע ויוצא -/
theorem shomer_chinam_exempt_theft_loss : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

/-- [Bava Metzia 33b:7] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): המפקיד אצל חבירו בהמה או כלים, ונגנבו או שאבדו -/
theorem shomer_chinam_liable_only_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 33b:7] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שילם ולא רצה לישבע -/
theorem paid_guardian_pays_theft_unpaid_does_not : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

end Daf_33b

namespace Daf_34a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 34a:9] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): דאי בעי פטר נפשיה בגניבה -/
theorem shomer_chinam_exempt_theft_not_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 34a:9] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): דאי בעי פטר נפשיה בשבורה ומתה -/
theorem shomer_sachar_exempt_ones_liable_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 34a:10] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): במתה מחמת מלאכה -/
theorem shoel_exempt_only_work_death : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 34a:8] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): השוכר פרה מחבירו -/
theorem socher_theft_liability_depends_on_shitta : guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false := by decide +kernel

end Daf_34a

namespace Daf_35b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 35b:5] (mishnah, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): ישבע השוכר שמתה כדרכה, והשואל ישלם לשוכר -/
theorem renter_exempt_borrower_liable_ones : ∀ s : GuardianShitta, guardianLiable s GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable s GuardianType.socher LossEvent.ones false = false := by intro s; cases s <;> decide

/-- [Bava Metzia 35b:5] (mishnah, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): ומתה כדרכה -/
theorem borrower_ones_vs_normal_wear : ∀ s : GuardianShitta, guardianLiable s GuardianType.shoel LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable s GuardianType.shoel LossEvent.ones false = true := by intro s; cases s <;> decide

end Daf_35b

namespace Daf_40b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 40b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): המשתכר אל ישתכר יותר על שתות -/
theorem shmuel_profit_sixth_boundary : evaluateOnaah 6 7 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 6 8 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 40b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): המשתכר אל ישתכר יותר על שתות -/
theorem shmuel_profit_under_exact_over_sixth : evaluateOnaah 12 13 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 12 14 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 12 15 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 40b:15] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): בין לצורכו בין לצורכה -/
theorem unpaid_bailee_exempt_accident_liable_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true := by decide +kernel

end Daf_40b

namespace Daf_41b
open Talmud.Semantics.MetaRules

/-- [Bava Metzia 41b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): שלא תאמר, דיו לבא מן הדין להיות כנידון -/
theorem bm41b_dayo_caps_kal_vachomer : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Bava Metzia 41b:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מה שואל בבעלים פטור -/
theorem bm41b_exempt_source_caps_all : ∀ (s : DayoShitta) (u : PenaltyTier), kerenInVictimDomain s PenaltyTier.exempt u = PenaltyTier.exempt := by intro s u; cases s <;> cases u <;> decide

/-- [Bava Metzia 41b:7] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): שלא תאמר דיו לבא מן הדין להיות כנדון -/
theorem bm41b_dayo_shitot_differ : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_41b

namespace Daf_42b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 42b:8] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מכדי בקרא שומר שכר דיתמי הוא -/
theorem shepherd_paid_guardian_liable_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 42b:7] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): לא הוה ידעינא דלא אכל -/
theorem paid_guardian_ones_exempt_negligence_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 42b:4] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אותבינהו בקרטליתא ואיגנוב -/
theorem unpaid_guardian_theft_exempt_paid_liable : guardianLiable GuardianShitta.rMeir GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

end Daf_42b

namespace Daf_43a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 43a:2] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): לפיכך אם אבדו אינו חייב באחריותן -/
theorem sealed_deposit_unpaid_guardian_not_liable_for_loss : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 43a:4] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אמר רב הונא: ואפילו נאנסו -/
theorem rav_huna_user_liable_even_for_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 43a:5] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ורב נחמן אמר: נאנסו לא -/
theorem rav_nachman_paid_guardian_not_liable_for_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false ≠ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false := by decide +kernel

end Daf_43a

namespace Daf_49b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 49b:5] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ארבעה כסף מעשרים וארבעה כסף לסלע -/
theorem onaah_mishnah_exact_sixth_refund : Talmud.Semantics.CivilLaw.evaluateOnaah 24 28 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 24 20 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Metzia 49b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שוי חמשא בשיתא ביטול מקח הויא -/
theorem rav_follows_item_value_cases : Talmud.Semantics.CivilLaw.evaluateOnaah 5 6 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 7 6 = Talmud.Semantics.CivilLaw.OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 49b:8] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): בתר מעות אזלינן, אידי ואידי אונאה הוי -/
theorem rav_shmuel_dispute_worth5_for6 : Talmud.Semantics.CivilLaw.evaluateOnaah 5 6 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 6 5 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 5 6 ≠ Talmud.Semantics.CivilLaw.evaluateOnaah 6 5 := by decide +kernel

/-- [Bava Metzia 49b:6] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): האונאה שמונה כסף מעשרים וארבע כסף לסלע -/
theorem tarfon_third_exceeds_sixth_standard : Talmud.Semantics.CivilLaw.evaluateOnaah 24 32 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale := by decide +kernel

end Daf_49b

namespace Daf_50a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 50a:3] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): רצה – קונה ומחזיר אונאה -/
theorem exact_sixth_refund_difference : evaluateOnaah 12 10 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 60 50 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Metzia 50a:2] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): מאי איכא בין שתות לפחות משתות -/
theorem sixth_differs_from_less_than_sixth : evaluateOnaah 6 5 ≠ evaluateOnaah 60 55 ∧ evaluateOnaah 60 55 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 50a:1] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שוה שש בחמש -/
theorem six_for_five_and_beyond_sixth : evaluateOnaah 6 5 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 6 4 = OnaahVerdict.voidableSale := by decide +kernel

end Daf_50a

namespace Daf_50b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 50b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות – נקנה מקח -/
theorem rava_less_than_sixth_sale_stands : Talmud.Semantics.CivilLaw.evaluateOnaah 60 69 = Talmud.Semantics.CivilLaw.OnaahVerdict.validNoRefund ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 60 51 = Talmud.Semantics.CivilLaw.OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 50b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שתות – קנה ומחזיר אונאה -/
theorem rava_exact_sixth_refund : Talmud.Semantics.CivilLaw.evaluateOnaah 60 70 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 60 50 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Metzia 50b:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): יותר על שתות – ביטול מקח -/
theorem rava_more_than_sixth_voidable : Talmud.Semantics.CivilLaw.evaluateOnaah 60 71 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 60 40 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 50b:9] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שתות – קנה ומחזיר אונאה, דברי רבי נתן -/
theorem beraita_three_ranges_distinct : Talmud.Semantics.CivilLaw.evaluateOnaah 600 700 = Talmud.Semantics.CivilLaw.OnaahVerdict.validRefundDifference ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 600 699 = Talmud.Semantics.CivilLaw.OnaahVerdict.validNoRefund ∧ Talmud.Semantics.CivilLaw.evaluateOnaah 600 701 = Talmud.Semantics.CivilLaw.OnaahVerdict.voidableSale := by decide +kernel

end Daf_50b

namespace Daf_51a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 51a:6] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): קרי שיתא ושויא חמשא -/
theorem bm51a_six_for_five_voidable : evaluateOnaah 5 6 = OnaahVerdict.voidableSale ∧ evaluateOnaah 10 11 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 51a:7] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): קרי שתין ושוי חמשין -/
theorem bm51a_sixty_for_fifty_voidable : evaluateOnaah 50 60 = OnaahVerdict.voidableSale ∧ evaluateOnaah 50 55 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 51a:9] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אחד הלוקח ואחד המוכר יש להן אונאה -/
theorem bm51a_buyer_and_seller_exact_sixth : evaluateOnaah 60 50 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 60 70 = OnaahVerdict.validRefundDifference := by decide +kernel

end Daf_51a

namespace Daf_51b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 51b:7] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): חפץ זה שאני מוכר לך במאתים יודע אני בו שאינו שוה אלא מנה -/
theorem seller_overcharge_maneh_matayim_voidable : evaluateOnaah 100 200 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 51b:7] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): חפץ זה שאני לוקח ממך במנה יודע אני בו ששוה מאתים -/
theorem buyer_underpay_maneh_matayim_voidable : evaluateOnaah 200 100 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 51b:11] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ארבע איסרות, איסר לדינר -/
theorem sela_four_isarot_within_ona_threshold : evaluateOnaah 96 92 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 96 80 = OnaahVerdict.validRefundDifference := by decide +kernel

end Daf_51b

namespace Daf_52a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 52a:8] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ארבעה איסרות, איסר לדינר -/
theorem meir_four_issar_per_dinar_is_sixth : evaluateOnaah 24 20 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Metzia 52a:8] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): עד כמה תהא הסלע חסירה ויהא בה אונאה -/
theorem sela_four_dinar_sixth_scaled : evaluateOnaah 96 80 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 96 81 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 52a:8] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): יתר על כן – מוכרה בשויה -/
theorem beyond_sixth_is_voidable : evaluateOnaah 24 19 = OnaahVerdict.voidableSale := by decide +kernel

end Daf_52a

namespace Daf_52b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 52b:1] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שפחתה יותר מכדי אונאתה -/
theorem onaah_beyond_sixth_voidable : evaluateOnaah 24 19 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 52b:1] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): דאכתי לא פחתה בכדי אונאתה -/
theorem onaah_below_sixth_no_refund : evaluateOnaah 24 21 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 52b:1] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): לא פחתה בכדי אונאתה -/
theorem onaah_exact_sixth_refund : evaluateOnaah 24 20 = OnaahVerdict.validRefundDifference := by decide +kernel

end Daf_52b

namespace Daf_55a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 55a:9] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): האונאה ארבעה כסף מעשרים וארבעה כסף לסלע, שתות למקח -/
theorem onaah_exact_sixth_sela : evaluateOnaah 24 28 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 24 20 = OnaahVerdict.validRefundDifference := by decide +kernel

/-- [Bava Metzia 55a:9] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): האונאה ארבעה כסף מעשרים וארבעה כסף לסלע, שתות למקח -/
theorem onaah_below_and_above_sixth : evaluateOnaah 24 27 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 24 29 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Bava Metzia 55a:8] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): והמוצא שוה פרוטה חייב להכריז -/
theorem finder_must_announce_marked_lost_item : ∀ s : YeiushShitta, mustReturnLostProperty s { hasIdentifyingMarkSiman := true, ownerKnewOfLossBeforeFound := false, ownerWouldDespairOnceAware := false, foundInMajorityNonJewishPublic := false } = true := by intro s; cases s <;> rfl

end Daf_55a

namespace Daf_57a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 57a:2] (memra, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): אונאה אין להם, ביטול מקח יש להן -/
theorem bitul_mekach_beyond_sixth_only : evaluateOnaah 100 200 = OnaahVerdict.voidableSale ∧ evaluateOnaah 600 700 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 600 650 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 57a:3] (memra, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): הקדש שוה מנה שחיללו על שוה פרוטה -/
theorem shmuel_gross_underpriced_redemption_voidable : evaluateOnaah 100 1 = OnaahVerdict.voidableSale ∧ evaluateOnaah 100 1 ≠ OnaahVerdict.validNoRefund := by decide +kernel

/-- [Bava Metzia 57a:5] (kushya, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): במאי עסקינן? אילימא בכדי אונאה -/
theorem exact_sixth_is_ona_not_bitul : evaluateOnaah 600 700 ≠ OnaahVerdict.voidableSale ∧ evaluateOnaah 600 701 = OnaahVerdict.voidableSale := by decide +kernel

end Daf_57a

namespace Daf_58a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 58a:3] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ושומר שכר בגניבה ואבידה חיובי מיחייב -/
theorem shomer_sachar_liable_theft_loss : Talmud.Semantics.CivilLaw.guardianLiable Talmud.Semantics.CivilLaw.GuardianShitta.rYehudah Talmud.Semantics.CivilLaw.GuardianType.shomerSachar Talmud.Semantics.CivilLaw.LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 58a:4] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אמר רבה: נגנבו – בלסטים מזויין -/
theorem shomer_sachar_exempt_armed_robbery_ones : Talmud.Semantics.CivilLaw.guardianLiable Talmud.Semantics.CivilLaw.GuardianShitta.rYehudah Talmud.Semantics.CivilLaw.GuardianType.shomerSachar Talmud.Semantics.CivilLaw.LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 58a:3] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): והא נגנבו או שאבדו קתני -/
theorem sachar_vs_chinam_theft_all_shittot : ∀ s : Talmud.Semantics.CivilLaw.GuardianShitta, Talmud.Semantics.CivilLaw.guardianLiable s Talmud.Semantics.CivilLaw.GuardianType.shomerSachar Talmud.Semantics.CivilLaw.LossEvent.geneivahVeaveidah false = true ∧ Talmud.Semantics.CivilLaw.guardianLiable s Talmud.Semantics.CivilLaw.GuardianType.shomerChinam Talmud.Semantics.CivilLaw.LossEvent.geneivahVeaveidah false = false := by intro s; cases s <;> decide

end Daf_58a

namespace Daf_80b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 80b:7] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): רבי מאיר אומר: כשומר חנם. רבי יהודה אומר: כשומר שכר. -/
theorem socher_meir_yehudah_theft : guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 80b:5] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כל האומנין – שומרי שכר הן -/
theorem craftsmen_paid_guardian_profile : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 80b:5] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שומר חנם -/
theorem unpaid_guardian_only_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 80b:12] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ושלחה ומתה – חייב -/
theorem borrower_liable_for_ones_death : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false := by decide +kernel

end Daf_80b

namespace Daf_81a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 81a:8] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): מפני שהוא כנושא שכר -/
theorem bm81a_return_trip_paid_guardian_exempt_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 81a:12] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שמירה בבעלים היא -/
theorem bm81a_bealav_exempts_but_separate_days_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 81a:13] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כולן נעשו שומרי שכר זה לזה -/
theorem bm81a_mutual_paid_guardians : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 81a:4] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): וכולן שאמרו ״טול את שלך והבא מעות״ – שומר חנם -/
theorem bm81a_tol_et_shelcha_unpaid_guardian : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false := by decide +kernel

end Daf_81a

namespace Daf_81b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 81b:1] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): הא שמירה בבעלים היא -/
theorem shemira_bealim_exempts_paid_guardian : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 81b:3] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שאלה בבעלים היא -/
theorem shaalah_bealim_exempts_borrower : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 81b:6] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שמור לי ואמר לו הנח לפני – שומר חנם -/
theorem shomer_chinam_only_peshiah : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

/-- [Bava Metzia 81b:11] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): הלוהו על המשכון – שומר שכר -/
theorem pledge_creditor_paid_guardian : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

end Daf_81b

namespace Daf_82a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 82a:3] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): הלוהו מעות – שומר חנם, הלוהו פירות – שומר שכר -/
theorem yehudah_money_chinam_fruit_sachar : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 82a:9] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): רבה אמר: כשומר חנם, רב יוסף אמר: כשומר שכר -/
theorem rabbah_rav_yosef_lost_object_guardian : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false ≠ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 82a:1] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כאן – שהלוהו מעות, כאן – שהלוהו פירות -/
theorem money_fruit_resolution_differs_only_on_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false ≠ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false := by decide +kernel

end Daf_82a

namespace Daf_82b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 82b:1] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): מצוה קא עביד שהלוהו, והוי שומר שכר -/
theorem pledge_holder_paid_vs_unpaid_on_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

/-- [Bava Metzia 82b:7] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כי לא פשע נמי שלומי בעי -/
theorem paid_guardian_pays_without_negligence_unpaid_does_not : guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 82b:5] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): וקיימא לן דבנתקל פושע פליגי -/
theorem stumbling_as_negligence_both_guardians_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah true = false := by decide +kernel

end Daf_82b

namespace Daf_83a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 83a:4] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): בשלמא שומר חנם – משתבע שלא פשע בה -/
theorem shomer_chinam_liable_only_for_negligence : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 83a:3] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=3/3): שומר חנם ישבע, נושא שכר ישלם -/
theorem chinam_swears_sachar_pays_theft : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true := by decide +kernel

/-- [Bava Metzia 83a:3] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): גמרא כרבי מאיר -/
theorem renter_theft_meir_vs_yehudah : guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true := by decide +kernel

end Daf_83a

namespace Daf_93a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 93a:15] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): והשואל משלם את הכל -/
theorem shoel_pays_all_bm93a : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false := by decide +kernel

/-- [Bava Metzia 93a:16] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ומשלמין את האבידה ואת הגניבה -/
theorem paid_guardian_theft_not_ones_bm93a : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

/-- [Bava Metzia 93a:18] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): רבי מאיר אומר: כשומר חנם, רבי יהודה אומר: כשומר שכר -/
theorem socher_meir_yehudah_dispute_bm93a : guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.peshiah false = guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.peshiah false := by decide +kernel

/-- [Bava Metzia 93a:19] (terutz, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ארבעה שומרין, ודיניהם שלשה -/
theorem renter_collapses_to_chinam_meir_bm93a : ∀ ev : LossEvent, guardianLiable GuardianShitta.rMeir GuardianType.socher ev false = guardianLiable GuardianShitta.rMeir GuardianType.shomerChinam ev false := by intro ev; cases ev <;> rfl

end Daf_93a

namespace Daf_93b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 93b:2] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אלו הם אונסין ששומר שכר פטור עליהן -/
theorem shomer_sachar_exempt_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 93b:5] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): תחילתו בפשיעה וסופו באונס, חייב -/
theorem shomer_sachar_negligence_start_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 93b:7] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שומר חנם שהיה לו לקדם ברועים ובמקלות ולא קידם – חייב -/
theorem shomer_chinam_negligence_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.geneivahVeaveidah false = false := by decide +kernel

end Daf_93b

namespace Daf_94a
open Talmud.Semantics.Status

/-- [Bava Metzia 94a:7] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): מעשה קודם לתנאי – אינו תנאי -/
theorem bm94a_act_before_condition_void : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Bava Metzia 94a:14] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא אי אפשר לו לקיימו – תנאו בטל -/
theorem bm94a_impossible_condition_void : tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := false, notAgainstTorah := true } : TenaiForm) = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := false, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Bava Metzia 94a:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): אבא חלפתא איש כפר חנניא אמר משום רבי מאיר -/
theorem bm94a_meir_requires_condition_before_act : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_94a

namespace Daf_95a
open Talmud.Semantics.MetaRules

/-- [Bava Metzia 95a:15] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem bm95a_dayo_caps_at_source : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.exempt PenaltyTier.full = PenaltyTier.exempt := by decide +kernel

/-- [Bava Metzia 95a:16] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): אלא למאן דלית ליה דיו מאי איכא למימר -/
theorem bm95a_dayo_shittot_differ : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_95a

namespace Daf_95b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 95b:2] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ומתה – פטור -/
theorem owner_with_exempts_borrower_and_renter : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 95b:4] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שוכר כשומר חנם דמי -/
theorem meir_renter_like_unpaid : guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 95b:3] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שוכר כשומר שכר דמי -/
theorem yehudah_renter_like_paid : guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.peshiah false = guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 95b:14] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כיון שיצאה מרשות משאיל שעה אחת בבעלים ומתה – פטור -/
theorem owner_present_exempts_borrower_all_shittot : ∀ s : GuardianShitta, guardianLiable s GuardianType.shoel LossEvent.meitahMachmatMelacha true = false ∧ guardianLiable s GuardianType.shoel LossEvent.ones true = false := by intro s; cases s <;> decide +kernel

end Daf_95b

namespace Daf_96a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 96a:1] (beraita, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): אם בעליו עמו לא ישלם -/
theorem bm96a_owner_with_borrower_exempt_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false := by decide +kernel

/-- [Bava Metzia 96a:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): בעליו אין עמו שלם ישלם -/
theorem bm96a_owner_absent_borrower_liable_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 96a:5] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): שבורה ומתה עדיפא, שכן חייב באונסין -/
theorem bm96a_shoel_liable_ones_unlike_chinam : ∀ s : GuardianShitta, guardianLiable s GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable s GuardianType.shomerChinam LossEvent.ones false = false := by intro s; cases s <;> decide

/-- [Bava Metzia 96a:7] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): הא רעהו עמו – פטור -/
theorem bm96a_rav_ashi_owner_with_exempts_guardians : guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.peshiah true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.geneivahVeaveidah true = false := by decide +kernel

end Daf_96a

namespace Daf_97a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 97a:6] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): נימא ליה: אשקיין מיא, דהוי שאילה בבעלים -/
theorem bm97a_sheilah_bebealim_exempts_shoel : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.geneivahVeaveidah true = false := by decide +kernel

/-- [Bava Metzia 97a:7] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שאיל ברישא והדר אשקייך -/
theorem bm97a_clever_borrow_first_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false := by decide +kernel

/-- [Bava Metzia 97a:4] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): כי מתה מחמת מלאכה דמי, או לא -/
theorem bm97a_death_from_work_exempts_shoel : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 97a:11] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פשיעה בבעלים היא -/
theorem bm97a_peshiah_bebealim_renter : guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.peshiah true = false := by decide +kernel

end Daf_97a

namespace Daf_97b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 97b:1] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): בשעה שהיתה שאולה מתה -/
theorem borrower_liable_when_died_while_borrowed : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 97b:2] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): והלה אומר: איני יודע – פטור -/
theorem renter_exempt_when_died_while_rented : guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.ones false = false := by decide +kernel

/-- [Bava Metzia 97b:3] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): זה אומר: שאולה, וזה אומר: שכורה -/
theorem borrowed_versus_rented_differ : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false ≠ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.ones false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.ones false ≠ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.ones false := by decide +kernel

end Daf_97b

namespace Daf_98b
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 98b:4] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): איזו מיהת דכדרכה מתה -/
theorem normal_death_exempts_shoel_and_socher : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.meitahMachmatMelacha false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.meitahMachmatMelacha false = false := by decide +kernel

/-- [Bava Metzia 98b:15] (mishnah, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): ושלחה ומתה – חייב -/
theorem shoel_liable_for_ones_without_owner : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.shoel LossEvent.ones false = true := by decide +kernel

/-- [Bava Metzia 98b:7] (machloket, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): דהא מיחייב בגניבה ואבידה -/
theorem socher_theft_loss_depends_on_shitta : guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.geneivahVeaveidah false = true ∧ guardianLiable GuardianShitta.rMeir GuardianType.socher LossEvent.geneivahVeaveidah false = false := by decide +kernel

/-- [Bava Metzia 98b:6] (kushya, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שאלה בבעלים, שכרה שלא בבעלים -/
theorem bealav_exempts_shoel_even_for_ones : guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones true = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shoel LossEvent.ones false = true := by decide +kernel

end Daf_98b

namespace Daf_106a
open Talmud.Semantics.CivilLaw

/-- [Bava Metzia 106a:14] (beraita, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): אומדין אותו אם יכול להציל – חייב -/
theorem shepherd_could_save_liable : guardianLiable GuardianShitta.rYehudah GuardianType.shomerChinam LossEvent.peshiah false = true ∧ guardianLiable GuardianShitta.rYehudah GuardianType.shomerSachar LossEvent.peshiah false = true := by decide +kernel

/-- [Bava Metzia 106a:14] (beraita, kernel=CivilLaw, app_votes=2/3, stmt_votes=1/3): ואם לאו – פטור -/
theorem shepherd_could_not_save_exempt : guardianLiable GuardianShitta.rMeir GuardianType.shomerChinam LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rMeir GuardianType.shomerSachar LossEvent.ones false = false ∧ guardianLiable GuardianShitta.rYehudah GuardianType.socher LossEvent.ones false = false := by decide +kernel

end Daf_106a

end Talmud.Semantics.Corpus.BavaMetzia
