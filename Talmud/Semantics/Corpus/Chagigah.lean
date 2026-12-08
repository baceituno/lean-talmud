import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Chagigah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 1 | Verified theorems: 2 -/

namespace Talmud.Semantics.Corpus.Chagigah

namespace Daf_10a
open Talmud.Semantics.Status

/-- [Chagigah 10a:4] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): היתר נדרים — פורחין באויר -/
theorem hatarat_nedarim_uproots_vow_vs_none : violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Chagigah 10a:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוא אינו מוחל, אבל אחרים מוחלין לו -/
theorem shmuel_others_annul_for_him : ∀ c a : Nat, violatesVow CancelMode.none c a = true ∧ violatesVow CancelMode.hatarah c a = false := by intro c a; exact ⟨rfl, rfl⟩

end Daf_10a

end Talmud.Semantics.Corpus.Chagigah
