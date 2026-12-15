import Talmud.Semantics.Liability
import Talmud.Semantics.Authority
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.Moed

/-! Layer 2 consensus-verified halakhic theorems for Tractate Megillah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 4 | Verified theorems: 12 -/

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

namespace Daf_5b
open Talmud.Semantics.Moed

/-- [Megillah 5b:9] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): מלאכה לא קבילו עלייהו -/
theorem purim_melacha_not_accepted : ∀ s : YomTovShitta, yomTovActPermitted s Festival.purim YomTovAct.buildingOrWriting = true := by intro s; cases s <;> rfl

/-- [Megillah 5b:10] (memra, kernel=Moed, app_votes=2/3, stmt_votes=1/3): לעשות אותם ימי משתה ושמחה -/
theorem purim_not_yomtov_unlike_pesach : isBiblicalYomTovOrFast Festival.purim = false ∧ isBiblicalYomTovOrFast Festival.pesach = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.purim YomTovAct.buildingOrWriting = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.pesach YomTovAct.buildingOrWriting = false := by decide +kernel

/-- [Megillah 5b:3] (beraita, kernel=Moed, app_votes=2/3, stmt_votes=1/3): מלמד שאסור בעשיית מלאכה -/
theorem yomtov_forbids_melacha_but_allows_food : ∀ s : YomTovShitta, yomTovActPermitted s Festival.sukkot YomTovAct.buildingOrWriting = false ∧ yomTovActPermitted s Festival.sukkot YomTovAct.foodPrepOchelNefesh = true := by intro s; cases s <;> exact ⟨rfl, rfl⟩

end Daf_5b

namespace Daf_7b
open Talmud.Semantics.Liability

/-- [Megillah 7b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=3/3): מתחייב בנפשו ופטור מן התשלומין -/
theorem capital_liability_exempts_payment : ∀ c : TortCase, c.simultaneousCapital = true → computePayment c = Payment.exempt := by intro c h; simp [computePayment, h]

/-- [Megillah 7b:17] (memra, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הא לענין תשלומין -/
theorem capital_cases_all_equal_payment : ∀ c d : TortCase, c.simultaneousCapital = true → d.simultaneousCapital = true → computePayment c = computePayment d := by intro c d hc hd; simp [computePayment, hc, hd]

/-- [Megillah 7b:18] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): רבי נחוניא בן הקנה היה עושה את יום הכפורים כשבת לתשלומין -/
theorem capital_flag_flips_payment_to_exempt : computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, true⟩ = Payment.exempt ∧ computePayment ⟨TortCategory.adam, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

end Daf_7b

namespace Daf_23b
open Talmud.Semantics.BerachotAndTefillah

/-- [Megillah 23b:4] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): ואין קורין בתורה -/
theorem torah_reading_needs_ten : liturgicalActPermitted LiturgicalAct.torahReading 9 = false ∧ liturgicalActPermitted LiturgicalAct.torahReading 10 = true := by decide +kernel

/-- [Megillah 23b:4] (mishnah, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=1/3): ואין נושאין את כפיהם -/
theorem priestly_blessing_needs_ten_unlike_private_amidah : liturgicalActPermitted LiturgicalAct.priestlyBlessing 9 = false ∧ liturgicalActPermitted LiturgicalAct.privateAmidah 1 = true := by decide +kernel

/-- [Megillah 23b:6] (memra, kernel=BerachotAndTefillah, app_votes=3/3, stmt_votes=2/3): כל דבר שבקדושה לא יהא פחות מעשרה -/
theorem minyan_acts_forbidden_below_ten : ∀ a : LiturgicalAct, requiresMinyan a = true → liturgicalActPermitted a 9 = false := by intro a h; cases a <;> simp_all [requiresMinyan, liturgicalActPermitted]

end Daf_23b

end Talmud.Semantics.Corpus.Megillah
