import Talmud.Semantics.Status

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sukkah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 2 | Verified theorems: 6 -/

namespace Talmud.Semantics.Corpus.Sukkah

namespace Daf_24a
open Talmud.Semantics.Status

/-- [Sukkah 24a:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): טעמא דרבי יהודה לאו משום דחייש לבקיעת נוד -/
theorem yehuda_no_bereirah_fails_all_levels : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah = false := by decide +kernel

/-- [Sukkah 24a:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אלא לדידך דיש ברירה -/
theorem meir_yesh_bereirah_works_all_levels : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true := by decide +kernel

/-- [Sukkah 24a:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): לדידי לית לי ברירה -/
theorem meir_yehuda_bereirah_dispute : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic ≠ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah ≠ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah := by decide +kernel

end Daf_24a

namespace Daf_41b
open Talmud.Semantics.Status

/-- [Sukkah 41b:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): מתנה על מנת להחזיר -/
theorem matana_al_menat_lehachzir_valid : tenaiValid TenaiShitta.rMeir (TenaiForm.mk true true true true true) = true ∧ tenaiValid TenaiShitta.rChaninaBenGamliel (TenaiForm.mk true true true true true) = true := by decide +kernel

/-- [Sukkah 41b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): נטלו ויצא בו, החזירו — יצא -/
theorem rava_etrog_returned_yatza : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true true) true = true := by decide +kernel

/-- [Sukkah 41b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): לא החזירו — לא יצא -/
theorem rava_etrog_not_returned_lo_yatza : conditionalActHolds TenaiShitta.rMeir (TenaiForm.mk true true true true true) false = false := by decide +kernel

end Daf_41b

end Talmud.Semantics.Corpus.Sukkah
