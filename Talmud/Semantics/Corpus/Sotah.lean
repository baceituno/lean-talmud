import Talmud.Semantics.Deontic
import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sotah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 2 | Verified theorems: 5 -/

namespace Talmud.Semantics.Corpus.Sotah

namespace Daf_18a
open Talmud.Semantics.Status

/-- [Sotah 18a:5] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): יש ברירה, או אין ברירה? תיקו -/
theorem sotah_bereirah_split_at_torah_level : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Sotah 18a:5] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): חזר וחלקן, מהו? -/
theorem sotah_bereirah_torah_forces_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s h; cases s <;> first | rfl | exact absurd h (by decide)

end Daf_18a

namespace Daf_26b
open Talmud.Semantics.Deontic

/-- [Sotah 26b:1] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הואיל ואסורה וקיימא, אימא לא -/
theorem sotah_already_forbidden_no_plain_layer : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false := by decide +kernel

/-- [Sotah 26b:6] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): היכא דקמיתסרא בהא זנות -/
theorem sotah_newly_forbidden_takes_effect : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rYosi Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true := by decide +kernel

/-- [Sotah 26b:1] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אחד לבעל ואחד לבועל -/
theorem sotah_two_simultaneous_prohibitions_bat_achat : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.batAchat = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.batAchat = true := by decide +kernel

end Daf_26b

end Talmud.Semantics.Corpus.Sotah
