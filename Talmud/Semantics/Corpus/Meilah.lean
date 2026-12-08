import Talmud.Semantics.Deontic
import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Meilah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 2 | Verified theorems: 5 -/

namespace Talmud.Semantics.Corpus.Meilah

namespace Daf_16a
open Talmud.Semantics.Deontic

/-- [Meilah 16a:7] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): האי תנא סבר איסור חל על איסור -/
theorem meilah_16a_issur_chal_al_issur_kolel : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahDouble Talmud.Semantics.Deontic.LayerMechanism.kolel = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahDouble Talmud.Semantics.Deontic.LayerMechanism.kolel = false := by decide +kernel

/-- [Meilah 16a:4] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אבר מן החי נוהג בטמאה -/
theorem meilah_16a_ever_min_hachai_mosif : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rYosi Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.mosif = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.mosif = false := by decide +kernel

end Daf_16a

namespace Daf_22a
open Talmud.Semantics.Status

/-- [Meilah 22a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ומיחל ושותה מיד, דברי רבי מאיר -/
theorem meir_yesh_bereirah_works_at_both_levels : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true := by decide +kernel

/-- [Meilah 22a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרים -/
theorem others_forbid_bereirah_dispute : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic := by decide +kernel

/-- [Meilah 22a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרים -/
theorem never_bereirah_blocks_every_level : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

end Daf_22a

end Talmud.Semantics.Corpus.Meilah
