import Talmud.Semantics.Liability
import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Megillah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 2 | Verified theorems: 6 -/

namespace Talmud.Semantics.Corpus.Megillah

namespace Daf_2a
open Talmud.Semantics.Authority

/-- [Megillah 2a:6] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חבירו אלא אם כן גדול ממנו בחכמה ובמנין -/
theorem equal_court_cannot_repeal_spread_takkanah : actionLawful RepealReading.rambam ⟨5, 5⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Megillah 2a:6] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אלא אם כן גדול ממנו בחכמה ובמנין -/
theorem greater_court_can_repeal_spread_takkanah : actionLawful RepealReading.rambam ⟨6, 6⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

/-- [Megillah 2a:6] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אתו רבנן ועקרי תקנתא דתקינו אנשי כנסת הגדולה -/
theorem lesser_rabbis_cannot_uproot_and_wisdom_alone_insufficient : actionLawful RepealReading.rambam ⟨3, 3⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ CourtRank.strictlyGreater ⟨9, 5⟩ ⟨5, 5⟩ = false := by decide +kernel

end Daf_2a

namespace Daf_7b
open Talmud.Semantics.Liability

/-- [Megillah 7b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=3/3): מתחייב בנפשו ופטור מן התשלומין -/
theorem capital_liability_exempts_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Megillah 7b:17] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הא לענין תשלומין -/
theorem capital_cases_all_equal_payment : ∀ c d : TortCase, c.simultaneousCapital = true → d.simultaneousCapital = true → computePayment c = computePayment d := by intro c d hc hd; simp [computePayment, hc, hd]

/-- [Megillah 7b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): רבי נחוניא בן הקנה היה עושה את יום הכפורים כשבת לתשלומין -/
theorem capital_flag_flips_payment_to_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_7b

end Talmud.Semantics.Corpus.Megillah
