import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Moed Katan.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 1 | Verified theorems: 4 -/

namespace Talmud.Semantics.Corpus.MoedKatan

namespace Daf_3b
open Talmud.Semantics.Authority

/-- [Moed Katan 3b:9] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חבירו אלא אם כן גדול ממנו בחכמה ובמנין -/
theorem mk3b_strictly_greater_both : CourtRank.strictlyGreater { wisdom := 2, number := 2 } { wisdom := 1, number := 1 } = true ∧ CourtRank.strictlyGreater { wisdom := 2, number := 1 } { wisdom := 1, number := 1 } = false ∧ CourtRank.strictlyGreater { wisdom := 1, number := 2 } { wisdom := 1, number := 1 } = false := by decide +kernel

/-- [Moed Katan 3b:9] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): רבן גמליאל ובית דינו היכי מצו מבטלי תקנתא דבית שמאי ובית הלל -/
theorem mk3b_equal_court_cannot_repeal_entrenched : actionLawful .rambam { wisdom := 5, number := 71 } { source := .rabbinicTakkanah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false := by decide +kernel

/-- [Moed Katan 3b:10] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): כל הרוצה לבטל — יבוא ויבטל -/
theorem mk3b_stipulation_allows_repeal : actionLawful .rambam { wisdom := 5, number := 71 } { source := .rabbinicTakkanah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = true := by decide +kernel

/-- [Moed Katan 3b:13] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): והני הלכתא נינהו? קראי נינהו -/
theorem mk3b_torah_norm_no_permanent_repeal : actionLawful .rambam { wisdom := 10, number := 100 } { source := .torah, enactingCourt := { wisdom := 1, number := 1 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false ∧ actionLawful .raavadTosafot { wisdom := 10, number := 100 } { source := .torah, enactingCourt := { wisdom := 1, number := 1 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false ∧ actionLawful .strictEntrenchment { wisdom := 10, number := 100 } { source := .torah, enactingCourt := { wisdom := 1, number := 1 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } .permanentRepeal = false := by decide +kernel

end Daf_3b

end Talmud.Semantics.Corpus.MoedKatan
