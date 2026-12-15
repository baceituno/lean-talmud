import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Kashrut
import Talmud.Semantics.FamilyStatus
import Talmud.Semantics.CivilLaw
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Kiddushin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 56 | Verified theorems: 163 -/

namespace Talmud.Semantics.Corpus.Kiddushin

namespace Daf_2b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 2b:5] (terutz, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): דמדעתה – אין, שלא מדעתה – לא -/
theorem kiddushin_without_consent_void : ∀ (s : KiddushinShitta) (m : KiddushinMode) (v : Nat) (w : Bool) (b : RelationBarrier), evaluateKiddushin s { mode := m, valuePerutot := v, twoKosherWitnesses := w, womanConsents := false, barrier := b } = KiddushinOutcome.void := by intro s m v w b; simp [evaluateKiddushin]

/-- [Kiddushin 2b:10] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): וביאה איקרי ״דרך״ -/
theorem biah_mode_valid_with_consent : ∀ (s : KiddushinShitta), evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide +kernel

end Daf_2b

namespace Daf_6b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 6b:7] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): המקדש במלוה – אינה מקודשת -/
theorem kiddushin_via_loan_void : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 6b:7] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): בהנאת מלוה – מקודשת -/
theorem kiddushin_loan_benefit_valid : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 6b:10] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): באשה – אינה מקודשת -/
theorem rava_return_condition_no_kiddushin : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitShammai ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

end Daf_6b

namespace Daf_7a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 7a:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): הילך מנה והתקדשי לפלוני -/
theorem maneh_kiddushin_valid_both_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 19200, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> rfl

/-- [Kiddushin 7a:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הילך מנה ואקדש אני לך -/
theorem maneh_and_i_betroth_not_void : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 19200, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } ≠ KiddushinOutcome.void := by intro s; cases s <;> decide

end Daf_7a

namespace Daf_8a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 8a:7] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אי אית ביה שוה פרוטה – אין, אי לא – לא -/
theorem kesef_needs_perutah : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 8a:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ונתן לה דינר – הרי זו מקודשת -/
theorem dinar_suffices_for_maneh : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 8a:16] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): או דינר של נחשת – אינה מקודשת -/
theorem copper_dinar_void_bad_dinar_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_8a

namespace Daf_8b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 8b:4] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): נטלתו וזרקתו לים או לאור או לכל דבר האבד -/
theorem thrown_money_no_kiddushin : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 8b:4] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הא קאמרה ליה: שקיל, לא בעינא -/
theorem refusal_voids_kiddushin : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 8b:6] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): על מנת שיקבלום לי -/
theorem conditional_receipt_valid_kiddushin : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide +kernel

end Daf_8b

namespace Daf_9a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 9a:6] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אף על פי שאין בו שוה פרוטה -/
theorem shtar_kiddushin_no_perutah_needed : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide

/-- [Kiddushin 9a:1] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לאו כלום הוא -/
theorem promise_without_value_kesef_void : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide

/-- [Kiddushin 9a:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בין על ידי עצמה, מדעתה -/
theorem shtar_kiddushin_requires_consent : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by intro s; cases s <;> decide

end Daf_9a

namespace Daf_9b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 9b:3] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רב פפא ורב שרביא אמרי: אינה מקודשת -/
theorem rav_papa_shtar_without_consent_void : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 9b:4] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מה יציאה בעינן דעת מקנה -/
theorem get_requires_husband_consent : getValid ({ writtenLishmah := true, husbandWilling := false, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = false := by decide +kernel

/-- [Kiddushin 9b:1] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): יציאה בעינן לשמה -/
theorem get_requires_lishmah : getValid ({ writtenLishmah := false, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = false := by decide +kernel

/-- [Kiddushin 9b:7] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): שנעשה לה בעל על ידי בעילה -/
theorem biah_kiddushin_valid_without_money : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide +kernel

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 10a:8] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): האב זכאי בבתו בקדושיה בכסף בשטר ובביאה -/
theorem three_modes_each_acquire : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 10a:10] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בת שלש שנים ויום אחד מתקדשת בביאה -/
theorem biah_needs_no_money_either_shitta : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide

end Daf_10a

namespace Daf_11a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 11a:6] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): בית שמאי אומרים בדינר -/
theorem kiddushin_11a_min_dispute : minKiddushinPerutot KiddushinShitta.beitShammai = 192 ∧ minKiddushinPerutot KiddushinShitta.beitHillel = 1 := by decide +kernel

/-- [Kiddushin 11a:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואין מתקדשת בפחות מדינר -/
theorem kiddushin_11a_less_than_dinar_void : evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 191, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 191, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 11a:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): שכן אשה מקפדת על עצמה -/
theorem kiddushin_11a_below_dinar_range : ∀ v : Nat, v < 192 → 1 ≤ v → evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := v, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := v, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_11a

namespace Daf_11b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 11b:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): בית הלל אומרים: בפרוטה ובשוה פרוטה -/
theorem beit_hillel_perutah_suffices : minKiddushinPerutot KiddushinShitta.beitHillel = 1 ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 11b:9] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): טעמייהו דבית שמאי, כדחזקיה -/
theorem shammai_hillel_dispute_one_perutah : evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 11b:10] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אי אמרת בשלמא דיהב לה דינר -/
theorem shammai_dinar_threshold : evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 191, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 191, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_11b

namespace Daf_12a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 12a:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אף אשה בפרוטה לא מיקדשא -/
theorem shammai_perutah_not_kiddushin : evaluateKiddushin KiddushinShitta.beitShammai (⟨KiddushinMode.kesef, 1, true, true, RelationBarrier.none⟩ : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 12a:3] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כיון דאפיקתיה מפרוטה – אוקמה אדינר -/
theorem shammai_dinar_threshold : minKiddushinPerutot KiddushinShitta.beitShammai = 192 ∧ evaluateKiddushin KiddushinShitta.beitShammai (⟨KiddushinMode.kesef, 191, true, true, RelationBarrier.none⟩ : KiddushinCase) = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitShammai (⟨KiddushinMode.kesef, 192, true, true, RelationBarrier.none⟩ : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 12a:5] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ובית הלל אומרים בפרוטה -/
theorem hillel_perutah_valid_shammai_void : evaluateKiddushin KiddushinShitta.beitHillel (⟨KiddushinMode.kesef, 1, true, true, RelationBarrier.none⟩ : KiddushinCase) = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitShammai (⟨KiddushinMode.kesef, 1, true, true, RelationBarrier.none⟩ : KiddushinCase) ≠ KiddushinOutcome.validPermitted := by decide +kernel

end Daf_12a

namespace Daf_12b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 12b:11] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): והא לית בה שוה פרוטה -/
theorem kiddushin_12b_no_perutah_void_then_one_valid : evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 0, true, true, RelationBarrier.none⟩ = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 1, true, true, RelationBarrier.none⟩ = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 12b:11] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): וכל שתיקותא דלאחר מתן מעות, לאו כלום היא -/
theorem kiddushin_12b_silence_after_money_void : evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 4, true, false, RelationBarrier.none⟩ = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 12b:12] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לאחר מתן מעות, רצתה – מקודשת, לא רצתה – אינה מקודשת -/
theorem kiddushin_12b_after_money_consent_dichotomy : evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 192, true, true, RelationBarrier.none⟩ = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 192, true, false, RelationBarrier.none⟩ = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 12b:4] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ניקיל באשת איש -/
theorem kiddushin_12b_eshet_ish_void : evaluateKiddushin KiddushinShitta.beitHillel ⟨KiddushinMode.kesef, 1, true, true, RelationBarrier.chayaveiKaret⟩ = KiddushinOutcome.void := by decide +kernel

end Daf_12b

namespace Daf_13a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 13a:6] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רצתה – מקודשת, לא רצתה – אינה מקודשת -/
theorem no_consent_no_kiddushin : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 13a:9] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): הא – דשדיך, הא – דלא שדיך -/
theorem shadach_vs_lo_shadach : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 13a:10] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אין אשה נקנית בפחות משוה פרוטה -/
theorem woman_not_acquired_below_perutah : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_13a

namespace Daf_19a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 19a:11] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אם יש שהות ביום כדי לעשות עמו שוה פרוטה – מקודשת, ואם לאו – אינה מקודשת -/
theorem perutah_worth_betroths_less_does_not : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 19a:14] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): וכי משייר בה שוה פרוטה – הוו קידושי -/
theorem remaining_perutah_suffices_for_kiddushin : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 2, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_19a

namespace Daf_19b
open Talmud.Semantics.Status

/-- [Kiddushin 19b:12] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): וכל המתנה על מה שכתוב בתורה – תנאו בטל -/
theorem torah_against_condition_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → tenaiValid s t = false := by intro s t h; cases s <;> simp [tenaiValid, h]

/-- [Kiddushin 19b:12] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): מפני שהתנה על מה שכתוב בתורה -/
theorem torah_against_condition_act_stands : ∀ (s : TenaiShitta) (t : TenaiForm), t.notAgainstTorah = false → conditionalActHolds s t false = true := by intro s t h; have h2 : tenaiValid s t = false := (by cases s <;> simp [tenaiValid, h]); simp [conditionalActHolds, h2]

/-- [Kiddushin 19b:13] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זו מקודשת, ותנאו בטל -/
theorem shaar_kesut_veonah_condition_void : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true false) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (TenaiForm.mk true true true true false) false = true := by decide +kernel

end Daf_19b

namespace Daf_29a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 29a:6] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): וכל מצות עשה שהזמן גרמה – אנשים חייבין ונשים פטורות -/
theorem time_bound_positive_exempts_women : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false ∧ mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Kiddushin 29a:6] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): וכל מצות עשה שלא הזמן גרמה – אחד האנשים ואחד הנשים חייבין -/
theorem non_time_bound_positive_obligates_both : ∀ w : Bool, mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := w, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Kiddushin 29a:7] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): וכל מצות לא תעשה, בין שהזמן גרמה בין שלא הזמן גרמה – אחד האנשים ואחד הנשים חייבין -/
theorem negative_commandments_obligate_women_regardless_of_time : ∀ tb w : Bool, mitzvahObligates { polarity := .negative, domain := .kashrut, timeBound := tb, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := w, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

end Daf_29a

namespace Daf_29b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 29b:4] (beraita, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): לפדות את בנו ולעלות לרגל -/
theorem pidyon_binds_without_temple_but_pilgrimage_does_not : mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Kiddushin 29b:4] (beraita, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): עולה לרגל, ואחר כך פודה את בנו -/
theorem pilgrimage_binds_man_not_woman_when_temple_stands : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

/-- [Kiddushin 29b:5] (memra, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): כל בכור בניך תפדה -/
theorem pidyon_haben_binds_adult_father_not_minor : mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true ∧ mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false := by decide +kernel

end Daf_29b

namespace Daf_30b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 30b:16] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אחד אנשים ואחד נשים חייבין -/
theorem parent_mitzvah_woman_obligated : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 30b:16] (kushya, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אין לי אלא איש, אשה מנין -/
theorem woman_needs_explicit_inclusion_if_timebound : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false := by decide +kernel

/-- [Kiddushin 30b:20] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מקלל אביו ואמו מות יומת -/
theorem cursing_parent_negative_binds_woman_with_stoning : mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.ethicsAndSpeech, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.sekilah } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true ∧ PenaltyGrade.rank PenaltyGrade.sekilah = 7 := by decide +kernel

end Daf_30b

namespace Daf_31a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 31a:4] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): שאתה ואמך חייבים בכבוד אביך -/
theorem mother_obligated_in_kibbud_av : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none : MitzvahSpec } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false : ObligationSubject } = true := by decide +kernel

/-- [Kiddushin 31a:4] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הנח כבוד אמך ועשה כבוד אביך -/
theorem son_and_mother_both_obligated_in_kibbud_av : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none : MitzvahSpec } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false : ObligationSubject } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none : MitzvahSpec } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false : ObligationSubject } = true := by decide +kernel

end Daf_31a

namespace Daf_32a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 32a:11] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): וחכמים אומרים ידונו בשריפה, שהסקילה חמורה -/
theorem sages_stoning_more_severe_than_burning : PenaltyGrade.sereifah.rank < PenaltyGrade.sekilah.rank := by decide +kernel

/-- [Kiddushin 32a:9] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): רבי שמעון אומר: ידונו בסקילה, שהשריפה חמורה -/
theorem shimon_burning_more_severe_contradicts_kernel_ranking : ¬ (PenaltyGrade.sekilah.rank < PenaltyGrade.sereifah.rank) := by decide +kernel

/-- [Kiddushin 32a:14] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): שאני ואבא חייבים במצוה -/
theorem adult_man_obligated_in_untimed_positive_mitzvah : mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

end Daf_32a

namespace Daf_33b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 33b:17] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): כל מצות עשה שהזמן גרמה -/
theorem time_bound_positive_exempts_woman : mitzvahObligates ({ polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } : ObligationSubject) = false := by decide +kernel

/-- [Kiddushin 33b:17] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): איזוהי מצות עשה שהזמן גרמה -/
theorem time_bound_positive_obligates_man : mitzvahObligates ({ polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } : ObligationSubject) = true := by decide +kernel

/-- [Kiddushin 33b:17] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): איזוהי מצות עשה שהזמן גרמה -/
theorem non_time_bound_positive_obligates_woman : mitzvahObligates ({ polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } : MitzvahSpec) ({ isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } : ObligationSubject) = true := by decide +kernel

end Daf_33b

namespace Daf_34b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 34b:2] (kushya, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): דמצות עשה שהזמן גרמה -/
theorem time_bound_positive_exempts_woman : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

/-- [Kiddushin 34b:12] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מצות עשה שלא הזמן גרמה נשים חייבות -/
theorem non_time_bound_positive_obligates_woman : mitzvahObligates { polarity := .positive, domain := .familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Kiddushin 34b:1] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מה להלן נשים חייבות -/
theorem explicitly_included_time_bound_obligates_woman : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

end Daf_34b

namespace Daf_36a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 36a:18] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): בני אהרן, ולא בנות אהרן -/
theorem hagashah_kohanim_only_excludes_women : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := true, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := true, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := true, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Kiddushin 36a:9] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מה להלן נשים פטורות, אף כאן נשים פטורות -/
theorem tefillin_time_bound_exempts_women : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.beliefAndTorah, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.beliefAndTorah, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 36a:15] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): נוהגים באנשים ולא בנשים, חוץ ממנחת סוטה ונזירה שהן מניפות -/
theorem mishnah_wave_offering_women_exception : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 36b:8] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): כל מצוה שהיא תלויה בארץ -/
theorem land_dependent_not_outside_land : ∀ (m : MitzvahSpec) (s : ObligationSubject), m.requiresLandOfIsrael = true → s.inLandOfIsrael = false → mitzvahObligates m s = false := by intro m s h1 h2; unfold mitzvahObligates; cases s.isAdult <;> simp [h1, h2]

/-- [Kiddushin 36b:8] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): נוהגת בין בארץ בין בחוצה לארץ -/
theorem land_independent_negative_binds_anywhere : ∀ (m : MitzvahSpec) (s : ObligationSubject), m.requiresLandOfIsrael = false → m.requiresTemple = false → m.kohanimOnly = false → m.polarity = MitzvahPolarity.negative → s.isAdult = true → mitzvahObligates m s = true := by intro m s h1 h2 h3 h4 h5; simp [mitzvahObligates, h1, h2, h3, h4, h5]

/-- [Kiddushin 36b:3] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): קבע לו כהן להזאתו -/
theorem kohen_only_excludes_non_kohen : ∀ (m : MitzvahSpec) (s : ObligationSubject), m.kohanimOnly = true → s.isKohen = false → mitzvahObligates m s = false := by intro m s h1 h2; unfold mitzvahObligates; cases s.isAdult <;> cases m.requiresLandOfIsrael <;> cases s.inLandOfIsrael <;> cases m.requiresTemple <;> cases s.templeStanding <;> simp [h1, h2]

end Daf_36b

namespace Daf_37a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 37a:3] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): כל מצוה שהיא חובת הגוף – נוהגת בין בארץ בין בחוץ לארץ -/
theorem guf_obligation_applies_outside_land : mitzvahObligates { polarity := .negative, domain := .beliefAndTorah, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 37a:3] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): חובת קרקע – אינה נוהגת אלא בארץ -/
theorem land_obligation_only_in_land : mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false ∧ mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 37a:10] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אף חדש נוהג בין בארץ בין בחוצה לארץ -/
theorem chadash_dispute_outside_land : mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false ∧ mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

end Daf_37a

namespace Daf_37b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 37b:10] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): חובת הגוף נוהגת בין בארץ ישראל בין בחוצה לארץ -/
theorem guf_obligation_land_independent : ∀ b : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := b, templeStanding := false } = true := by intro b; cases b <;> decide

/-- [Kiddushin 37b:12] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): בזמן דאיכא פסח – אין, בזמן דליכא פסח – לא -/
theorem matzah_maror_not_tied_to_temple : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide

/-- [Kiddushin 37b:11] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): בזמן דליכא קרבן – לא -/
theorem chelev_dam_binds_without_sacrifice : ∀ b c : Bool, mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.kashrut, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.karet } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := b, templeStanding := c } = true := by intro b c; cases b <;> cases c <;> decide

end Daf_37b

namespace Daf_38a
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 38a:8] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): ונוהגות בין בארץ בין בחוצה לארץ -/
theorem chadash_obligates_outside_land : mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 38a:8] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): שלש מצות נצטוו ישראל בכניסתן לארץ -/
theorem land_dependent_contrast_with_chadash : mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false ∧ mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 38a:10] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אינו דין שינהגו בין בארץ בין בחוצה לארץ -/
theorem kilayim_obligates_woman_outside_land : mitzvahObligates { polarity := .negative, domain := .agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .lashes } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

end Daf_38a

namespace Daf_38b
open Talmud.Semantics.Mitzvot

/-- [Kiddushin 38b:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אינה נוהגת אלא בארץ -/
theorem land_bound_mitzvah_only_in_land : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false := by decide +kernel

/-- [Kiddushin 38b:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): חוץ מן השמטת כספים ושילוח עבדים -/
theorem shemitat_kesafim_applies_outside_land : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.civilAndTort, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true := by decide +kernel

/-- [Kiddushin 38b:5] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): יובל היא -/
theorem shiluach_avadim_not_land_bound : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.civilAndTort, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.civilAndTort, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := false } = false := by decide +kernel

end Daf_38b

namespace Daf_39a
open Talmud.Semantics.TempleAndPurity

/-- [Kiddushin 39a:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ערלה בחוצה לארץ הלכה למשה מסיני -/
theorem orlah_first_three_years_forbidden : ∀ y : Nat, y ≤ 3 → Talmud.Semantics.TempleAndPurity.treeFruitStatus y = Talmud.Semantics.TempleAndPurity.TreeFruitStatus.orlahForbiddenBenefit := by intro y h; simp [Talmud.Semantics.TempleAndPurity.treeFruitStatus, h]

/-- [Kiddushin 39a:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אין ערלה בחוצה לארץ -/
theorem orlah_not_permitted_in_year_three_kernel : Talmud.Semantics.TempleAndPurity.treeFruitStatus 3 ≠ Talmud.Semantics.TempleAndPurity.TreeFruitStatus.ordinaryPermitted ∧ Talmud.Semantics.TempleAndPurity.treeFruitStatus 4 = Talmud.Semantics.TempleAndPurity.TreeFruitStatus.netaRevaiRedeemable := by decide +kernel

end Daf_39a

namespace Daf_42b
open Talmud.Semantics.CivilLaw

/-- [Kiddushin 42b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=1/3): פחות משתות – נקנה מקח -/
theorem kid42b_less_than_sixth_valid : evaluateOnaah 600 650 = OnaahVerdict.validNoRefund ∧ evaluateOnaah 600 550 = OnaahVerdict.validNoRefund := by decide +kernel

/-- [Kiddushin 42b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): יתר על שתות – בטל מקח -/
theorem kid42b_more_than_sixth_voidable : evaluateOnaah 600 701 = OnaahVerdict.voidableSale ∧ evaluateOnaah 600 499 = OnaahVerdict.voidableSale := by decide +kernel

/-- [Kiddushin 42b:2] (memra, kernel=CivilLaw, app_votes=3/3, stmt_votes=2/3): שתות – קנה, ומחזיר אונאה -/
theorem kid42b_exact_sixth_refund : evaluateOnaah 600 700 = OnaahVerdict.validRefundDifference ∧ evaluateOnaah 600 500 = OnaahVerdict.validRefundDifference := by decide +kernel

end Daf_42b

namespace Daf_44a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 44a:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): קידושין, דמדעתה -/
theorem kiddushin_without_woman_consent_void : ∀ s, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 500, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 44a:4] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מה קידושין דמדעתה -/
theorem kiddushin_consent_makes_difference : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 44a:3] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): העושה מאמר ביבמתו שלא מדעתה -/
theorem yevamah_subject_to_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_44a

namespace Daf_46a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 46a:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אם יש באחת מהן שוה פרוטה – מקודשת -/
theorem kiddushin_46a_one_perutah_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 46a:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): ואם לאו – אינה מקודשת -/
theorem kiddushin_46a_no_perutah_void : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 46a:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אם יש שוה פרוטה בכולן – מקודשת -/
theorem kiddushin_46a_combined_value_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 3, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_46a

namespace Daf_46b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 46b:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אדם יודע שאין קידושין תופסין באחותו -/
theorem sister_kiddushin_void_both_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 46b:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אדם יודע שאין קידושין תופסין באחותו -/
theorem sister_void_vs_lavim_takes_effect : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } : KiddushinCase) = KiddushinOutcome.validButProhibited ∧ evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 46b:2] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רב אמר: מעות חוזרים -/
theorem sister_kesef_void_even_with_full_value : evaluateKiddushin KiddushinShitta.beitShammai ({ mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

end Daf_46b

namespace Daf_47a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 47a:2] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אם יש בכולן שוה פרוטה – מקודשת -/
theorem kiddushin_47a_perutah_in_total_valid : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 47a:2] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ואם לאו – אינה מקודשת -/
theorem kiddushin_47a_no_perutah_void : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 47a:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי זו מקודשת וישלים -/
theorem kiddushin_47a_dinar_valid_both_shittot : evaluateKiddushin KiddushinShitta.beitShammai ({ mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

end Daf_47a

namespace Daf_48a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 48a:5] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רבי אלעזר אומר: מקודשת -/
theorem kiddushin_shtar_valid_reflecting_eleazar : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.shtar, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 48a:5] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): שמין את הנייר -/
theorem kiddushin_sages_paper_perutah_appraisal : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 48a:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מה יציאה בעינן לשמה -/
theorem get_requires_lishmah_48a : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Kiddushin 48a:11] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רב פפא ורב שרביא אמרי: אינה מקודשת -/
theorem kiddushin_without_consent_void : ∀ (s : KiddushinShitta) (c : KiddushinCase), c.womanConsents = false → evaluateKiddushin s c = KiddushinOutcome.void := by intro s c h; simp [evaluateKiddushin, h]

end Daf_48a

namespace Daf_49b
open Talmud.Semantics.Status

/-- [Kiddushin 49b:11] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאני כהן -/
theorem kohen_found_levi_not_betrothed : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 49b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): ודברים שבלב אינם דברים -/
theorem unspoken_condition_act_stands : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) c = true := by decide +kernel

/-- [Kiddushin 49b:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוי דברים שבלב -/
theorem unspoken_condition_shitta_split : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_49b

namespace Daf_50a
open Talmud.Semantics.Status

/-- [Kiddushin 50a:16] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאין עליה נדרים, ונמצאו עליה נדרים – אינה מקודשת -/
theorem kiddushin_nedarim_condition_unmet : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ = true := by decide +kernel

/-- [Kiddushin 50a:17] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שאין עליה מומין ונמצאו בה מומין – אינה מקודשת -/
theorem kiddushin_mumin_condition_tracks_fact : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true := by decide +kernel

/-- [Kiddushin 50a:12] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ״הרי היא במקום פלוני״ וקדשה במקום אחר – הרי זו מקודשת -/
theorem kiddushin_hare_hi_bemakom_act_stands : tenaiValid TenaiShitta.rMeir ⟨false, false, false, true, true⟩ = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨false, false, false, true, true⟩ false = true := by decide +kernel

end Daf_50a

namespace Daf_50b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 50b:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): המקדש אשה ובתה או אשה ואחותה כאחת – אינן מקודשות -/
theorem kiddushin_woman_and_sister_void : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1000, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitShammai ({ mode := KiddushinMode.kesef, valuePerutot := 1000, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 50b:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אין קידושין תופסין בפחות משוה פרוטה -/
theorem kiddushin_less_than_perutah_void : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 50b:12] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): לא יהא לו ליקוחים אפילו באחת מהם -/
theorem kiddushin_karet_barrier_always_void : ∀ (s : KiddushinShitta) (c : KiddushinCase), c.barrier = RelationBarrier.chayaveiKaret → evaluateKiddushin s c = KiddushinOutcome.void := by intro s c h; simp [evaluateKiddushin, h]

end Daf_50b

namespace Daf_52a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 52a:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): המקדש בפירות שביעית – מקודשת -/
theorem kiddushin_money_valid_hillel_not_shammai : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitShammai { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 52a:3] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): וחליצה מאחד מהן -/
theorem yibbum_chalitzah_required_unless_ervah : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired ∧ evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := true } = YibbumVerdict.exemptByErvah := by decide +kernel

/-- [Kiddushin 52a:8] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): קידושין שאין מסורים לביאה -/
theorem kiddushin_forbidden_union_distinction : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.biah, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

end Daf_52a

namespace Daf_53b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 53b:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): לפי שאין אשה רוצה -/
theorem no_consent_voids_kiddushin : ∀ (s : KiddushinShitta) (c : KiddushinCase), c.womanConsents = false → evaluateKiddushin s c = KiddushinOutcome.void := by intro s c h; unfold evaluateKiddushin; simp [h]

/-- [Kiddushin 53b:4] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): איהי לא ניחא לה משום טירחא דאורחא -/
theorem consent_is_the_only_difference : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := false, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

end Daf_53b

namespace Daf_56b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 56b:3] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אינה מקודשת -/
theorem forbidden_item_kiddushin_void_hillel : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by decide +kernel

/-- [Kiddushin 56b:3] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מכרן וקידש בדמיהן -/
theorem sale_proceeds_kiddushin_valid : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 56b:3] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אינה מקודשת -/
theorem forbidden_item_void_both_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

end Daf_56b

namespace Daf_57b
open Talmud.Semantics.Kashrut

/-- [Kiddushin 57b:9] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): אחד איסור אכילה, ואחד איסור הנאה, ואחד איסור בישול -/
theorem kiddushin_57b_basar_bechalav_three_prohibitions : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.derivingBenefit = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Kiddushin 57b:9] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לא תבשל גדי בחלב אמו -/
theorem kiddushin_57b_domesticated_forbidden_all_shittot_actions : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.domesticatedMammal a = MeatMilkVerdict.forbiddenTorah := by intro s a; cases s <;> cases a <;> rfl

/-- [Kiddushin 57b:10] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): מתניתין דלא כי האי תנא -/
theorem kiddushin_57b_benefit_not_permitted_against_shimon_ben_yehuda : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.derivingBenefit ≠ MeatMilkVerdict.permitted := by decide +kernel

end Daf_57b

namespace Daf_58a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 58a:13] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הרי זו מקודשת, ואפילו ישראל -/
theorem kiddushin_terumot_valid_with_value : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 58a:14] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): טובת הנאה אינה ממון -/
theorem kiddushin_tovat_hana_not_money_void : ∀ s : KiddushinShitta, evaluateKiddushin s ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) = KiddushinOutcome.void := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 58a:3] (machloket, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): רבי שמעון אומר: מקודשת, וחכמים אומרים: אינה מקודשת -/
theorem kiddushin_value_dispute_outcomes_differ : evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) ≠ evaluateKiddushin KiddushinShitta.beitHillel ({ mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } : KiddushinCase) := by decide +kernel

end Daf_58a

namespace Daf_59a
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 59a:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): מקודשת, ואף על פי שנתאכלו המעות -/
theorem kiddushin_kesef_valid_despite_money_consumed : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by decide +kernel

/-- [Kiddushin 59a:11] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בתורת קידושין יהבינהו ניהלה -/
theorem kiddushin_kesef_given_as_kiddushin_valid_both_shittot : ∀ s : KiddushinShitta, evaluateKiddushin s { mode := KiddushinMode.kesef, valuePerutot := 192, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted := by intro s; cases s <;> decide +kernel

/-- [Kiddushin 59a:15] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): כל כמה דלא מטא גיטא לידה -/
theorem get_not_delivered_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_59a

namespace Daf_60a
open Talmud.Semantics.Status

/-- [Kiddushin 60a:12] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתן לה בתוך שלשים – מקודשת, ואם לאו – אינה מקודשת -/
theorem kid60a_unfulfilled_condition_no_kiddushin : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ true = true := by decide +kernel

/-- [Kiddushin 60a:14] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): מקיים תנאה ואזיל -/
theorem kid60a_rav_huna_vehu_yiten_is_condition : tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 60a:13] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): על מנת שיש לי מאתים זוז -/
theorem kid60a_existing_condition_met_holds_all_shittot : ∀ s : TenaiShitta, conditionalActHolds s ⟨true, true, true, true, true⟩ true = true := by intro s; cases s <;> decide +kernel

end Daf_60a

namespace Daf_60b
open Talmud.Semantics.Status

/-- [Kiddushin 60b:4] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): לאחר לא תנשא עד שתתן -/
theorem kid60b_unmet_valid_condition_blocks_act : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 60b:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתנה – אין זקוקה ליבם, לא נתנה – זקוקה ליבם -/
theorem kid60b_condition_met_or_unmet_rMeir : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) true = true ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Kiddushin 60b:17] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואם הראה בבקעה – אינה מקודשת -/
theorem kid60b_valid_condition_act_iff_met : ∀ (s : TenaiShitta) (t : TenaiForm) (c : Bool), tenaiValid s t = true → conditionalActHolds s t c = c := by intro s t c h; simp [conditionalActHolds, h]

end Daf_60b

namespace Daf_61a
open Talmud.Semantics.Status

/-- [Kiddushin 61a:9] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): כל תנאי שאינו כתנאי בני גד ובני ראובן -/
theorem rMeir_requires_doubled : tenaiValid TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Kiddushin 61a:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): צריך הדבר לאומרו -/
theorem rMeir_valid_implies_rChanina_valid : ∀ t : TenaiForm, tenaiValid TenaiShitta.rMeir t = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t h; rcases t with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [tenaiValid]

/-- [Kiddushin 61a:11] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): לאו לתנאי כפול הוא דאתא -/
theorem undoubled_condition_void_for_rMeir : conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_61a

namespace Daf_61b
open Talmud.Semantics.Status

/-- [Kiddushin 61b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): ורבי חנינא בן גמליאל אמר -/
theorem kiddushin_61b_doubling_dispute : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Kiddushin 61b:4] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): כפילו גרם לו -/
theorem kiddushin_61b_doubled_condition_effect : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false ∧ conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true := by decide +kernel

/-- [Kiddushin 61b:6] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): כפילה לשאר נכסים הוא דקמהני -/
theorem kiddushin_61b_meir_valid_implies_chanina_valid : ∀ t : TenaiForm, tenaiValid TenaiShitta.rMeir t = true → tenaiValid TenaiShitta.rChaninaBenGamliel t = true := by intro t; rcases t with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Daf_61b

namespace Daf_62a
open Talmud.Semantics.Status

/-- [Kiddushin 62a:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): בשלמא לרבי חנינא בן גמליאל -/
theorem undoubled_condition_meir_vs_chanina : tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true ∧ tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false := by decide +kernel

/-- [Kiddushin 62a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): בשלמא לרבי מאיר, היינו דכתיב -/
theorem failed_undoubled_condition_act_outcome : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 62a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוא יתחטא בו ביום השלישי -/
theorem full_condition_valid_both : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, true⟩ = true ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, true⟩ = true := by decide +kernel

end Daf_62a

namespace Daf_63a
open Talmud.Semantics.Status

/-- [Kiddushin 63a:7] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): דבר עליה לשלטון ועשה עמה כפועל – מקודשת, ואם לאו – אינה מקודשת -/
theorem kiddushin_63a_al_menat_shilton : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, true, true, true⟩ false = false := by decide +kernel

/-- [Kiddushin 63a:14] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): רצה האב – מקודשת, ואם לאו – אינה מקודשת -/
theorem kiddushin_63a_al_menat_father_wills : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ c = c := by decide +kernel

/-- [Kiddushin 63a:6] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי עקיבא אומר: יפר, שמא תעדיף עליו יתר מן הראוי לו -/
theorem kiddushin_63a_akiva_hafarah_prospective : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

end Daf_63a

namespace Daf_67b
open Talmud.Semantics.FamilyStatus

/-- [Kiddushin 67b:16] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אף כל עריות כולם לא תפסי בה קידושין -/
theorem ervah_kiddushin_void : ∀ (s : KiddushinShitta) (c : KiddushinCase), c.barrier = RelationBarrier.chayaveiKaret → evaluateKiddushin s c = KiddushinOutcome.void := by intro s c h; simp [evaluateKiddushin, h]

/-- [Kiddushin 67b:11] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בכרת לא תפסי בה קידושין -/
theorem karet_void_vs_lavim_valid : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiKaret } = KiddushinOutcome.void ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.chayaveiLavim } = KiddushinOutcome.validButProhibited := by decide +kernel

/-- [Kiddushin 67b:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): חייבין על זדונה כרת ועל שגגתה חטאת -/
theorem ervah_void_independent_of_shitta : ∀ c : KiddushinCase, c.barrier = RelationBarrier.chayaveiKaret → evaluateKiddushin KiddushinShitta.beitHillel c = evaluateKiddushin KiddushinShitta.beitShammai c := by intro c h; simp [evaluateKiddushin, h]

end Daf_67b

namespace Daf_73a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 73a:8] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב כשרים אצלה -/
theorem shetuki_rov_kosher : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

/-- [Kiddushin 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): וכל קבוע כמחצה על מחצה דמי -/
theorem kavua_not_permitted : ∀ r : EvidenceRule, permittedByEvidence r ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by intro r; cases r <;> rfl

/-- [Kiddushin 73a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש – מרובא פריש -/
theorem rov_beats_karov_nonfixed : ∀ n : Bool, permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := n } : EvidenceCase) = true := by intro n; cases n <;> rfl

end Daf_73a

namespace Daf_75a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 75a:9] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוי ספק ספיקא, וספק ספיקא לקולא -/
theorem kiddushin_75a_sfek_sfeika_almanat_isa : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Kiddushin 75a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): משום דרוב כשרים אצלה -/
theorem kiddushin_75a_rov_kesherim_permits : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

/-- [Kiddushin 75a:18] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אבל הכא דרוב פסולים אצלה -/
theorem kiddushin_75a_rov_pesulim_stringent : permittedByEvidence EvidenceRule.standardRov ⟨false, false, true⟩ = false ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, false, true⟩ = true := by decide +kernel

end Daf_75a

namespace Daf_77b
open Talmud.Semantics.Deontic

/-- [Kiddushin 77b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האי תנא איסור חל על איסור לית ליה -/
theorem rava_mosif_not_plain_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Kiddushin 77b:10] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבי שמעון אומר: האוכל נבילה ביום הכפורים – פטור -/
theorem rshimon_vs_chachamim_yom_kippur_neveilah : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true := by decide +kernel

/-- [Kiddushin 77b:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אלמנה אסורה לכהן גדול ושריא לכהן הדיוט -/
theorem permitted_first_then_prohibition_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_77b

namespace Daf_78a
open Talmud.Semantics.Deontic

/-- [Kiddushin 78a:2] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כהן גדול באלמנה לוקה שתים -/
theorem kohen_gadol_almana_two_prohibitions_take_effect : ∀ s : LayeringShitta, prohibitionTakesEffect s Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect s Severity.torahSimple Severity.permitted LayerMechanism.batAchat = false := by intro s; cases s <;> decide

/-- [Kiddushin 78a:6] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): וקרא אסמכתא בעלמא -/
theorem chalutza_rabbinic_below_torah_lav : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.permitted < Severity.rank Severity.rabbinic := by decide

end Daf_78a

namespace Daf_80a
open Talmud.Semantics.MetaRules

/-- [Kiddushin 80a:7] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא וחזקה – רובא עדיף -/
theorem rabbanan_rov_over_chazaka_child_dough : Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false := by decide +kernel

/-- [Kiddushin 80a:9] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אם רוב שרצים – טמאה -/
theorem sheratzim_frogs_rov_determines_status : (Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false) ∧ (Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true) := by decide +kernel

/-- [Kiddushin 80a:7] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מיעוטא כמאן דליתיה דמי -/
theorem minority_ignored_when_not_fixed : ∀ c : Talmud.Semantics.MetaRules.EvidenceCase, c.isFixedPlace = false → Talmud.Semantics.MetaRules.permittedByEvidence Talmud.Semantics.MetaRules.EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [Talmud.Semantics.MetaRules.permittedByEvidence, h]

end Daf_80a

end Talmud.Semantics.Corpus.Kiddushin
