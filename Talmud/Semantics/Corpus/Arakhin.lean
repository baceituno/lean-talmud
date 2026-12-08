import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Arakhin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 1 | Verified theorems: 2 -/

namespace Talmud.Semantics.Corpus.Arakhin

namespace Daf_23a
open Talmud.Semantics.Status

/-- [Arakhin 23a:5] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): יש לו הפרה, ומר סבר: אין לו הפרה -/
theorem arakhin_23a_hafarah_vs_none : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Arakhin 23a:7] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): נדר שהודר ברבים יש לו הפרה, על דעת רבים אין לו הפרה -/
theorem arakhin_23a_hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

end Daf_23a

end Talmud.Semantics.Corpus.Arakhin
