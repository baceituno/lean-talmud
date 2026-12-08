import Talmud.Semantics.Authority

/-! Layer 2 consensus-verified halakhic theorems for Tractate Berakhot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 1 | Verified theorems: 2 -/

namespace Talmud.Semantics.Corpus.Berakhot

namespace Daf_63a
open Talmud.Semantics.Authority

/-- [Berakhot 63a:25] (machloket, kernel=Authority, app_votes=2/3, stmt_votes=1/3): כבר בנית ואי אתה יכול לסתור, כבר גדרת ואי אתה יכול לפרוץ -/
theorem entrenched_gezeirah_no_permanent_repeal_strict : actionLawful RepealReading.strictEntrenchment (CourtRank.mk 9 9) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Berakhot 63a:25] (memra, kernel=Authority, app_votes=2/3, stmt_votes=1/3): כבר בנית ואי אתה יכול לסתור, כבר גדרת ואי אתה יכול לפרוץ -/
theorem equal_court_cannot_repeal_but_bypass_remains : actionLawful RepealReading.rambam (CourtRank.mk 5 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.rambam (CourtRank.mk 5 5) (HalakhicNorm.mk NormSource.rabbinicGezeirah (CourtRank.mk 5 5) true true true false) = true := by decide +kernel

end Daf_63a

end Talmud.Semantics.Corpus.Berakhot
