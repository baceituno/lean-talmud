import Talmud.Semantics.Deontic

/-!
# Verified Sugya 2: Keritot 14a, Yevamot 32a, Chullin 100b (Issur Chal Al Issur & Aseh Docheh Lo Ta'aseh)

Cross-tractate verification of:
1. Tannaitic divergence between R. Shimon, R. Yosi, and Chachamim on prohibition layering.
2. Exact witnesses separating `kolel`, `mosif`, `bat achat`, and `plain`.
3. `Aseh docheh lo ta'aseh` boundaries (Yevamot 3b–8a).
-/

namespace Talmud.Semantics.Sugyot.Keritot14a

open Talmud.Semantics.Deontic

/-- Across all Tannaitic shittot, a plain subsequent prohibition never takes effect atop an active
Torah prohibition (`ein issur chal al issur`). -/
theorem plain_never_layers :
    ∀ s ∈ ([.rShimon, .chachamim, .rYosi] : List LayeringShitta),
    ∀ f ∈ ([.torahSimple, .torahDouble, .torahKaret, .torahCapital] : List Severity),
    ∀ g ∈ ([.torahSimple, .torahDouble, .torahKaret, .torahCapital] : List Severity),
      prohibitionTakesEffect s f g .plain = false := by
  decide +kernel

/-- Across all Tannaitic shittot, simultaneous prohibitions (`issur bat achat`) both take effect. -/
theorem bat_achat_always_layers :
    ∀ s ∈ ([.rShimon, .chachamim, .rYosi] : List LayeringShitta),
      prohibitionTakesEffect s .torahSimple .torahKaret .batAchat = true := by
  decide +kernel

/-- Classic separation witness (Keritot 14a / Shevuot 24a): eating `nevelah` on Yom Kippur (`issur kolel`,
because Yom Kippur forbids previously permitted food as well as `nevelah`). Chachamim hold Yom Kippur
takes effect; R. Shimon holds it does not. -/
theorem nevelah_on_yom_kippur_witness :
    prohibitionTakesEffect .chachamim .torahSimple .torahKaret .kolel = true ∧
    prohibitionTakesEffect .rShimon   .torahSimple .torahKaret .kolel = false := by
  decide +kernel

/-- Separation witness for R. Yosi vs. R. Shimon and Chachamim: `issur mosif` (e.g. adding prohibition
of benefit or broadening forbidden persons, Yevamot 32a) holds for R. Yosi and Chachamim but fails
for R. Shimon, while `kolel` separates R. Yosi from Chachamim. -/
theorem three_way_tannaitic_separation :
    prohibitionTakesEffect .rShimon   .torahSimple .torahKaret .mosif = false ∧
    prohibitionTakesEffect .rYosi     .torahSimple .torahKaret .mosif = true  ∧
    prohibitionTakesEffect .rYosi     .torahSimple .torahKaret .kolel = false ∧
    prohibitionTakesEffect .chachamim .torahSimple .torahKaret .kolel = true := by
  decide +kernel

/-- `Aseh docheh lo ta'aseh` (Yevamot 3b–8a): overrides a simple Torah prohibition when simultaneous
and unavoidable, but never overrides a double prohibition (`aseh velo ta'aseh`), `karet`, or capital law. -/
theorem aseh_overrides_simple_lav :
    asehOverridesLav ⟨true, false, .torahSimple⟩ = true := by decide +kernel

theorem aseh_blocked_when_both_possible :
    asehOverridesLav ⟨true, true, .torahSimple⟩ = false := by decide +kernel

theorem aseh_blocked_by_karet_or_double :
    ∀ sev ∈ ([.torahDouble, .torahKaret, .torahCapital] : List Severity),
      asehOverridesLav ⟨true, false, sev⟩ = false := by
  decide +kernel

end Talmud.Semantics.Sugyot.Keritot14a
