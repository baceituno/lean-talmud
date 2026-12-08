import Talmud.Semantics.MetaRules

/-!
# Verified Sugya 5: Bava Kamma 25a, Bava Batra 23b, Ketubot 9a & 15a (Dayo, Rov vs. Karov, Sfek Sfeika)

Proves:
1. Exact separation between R. Tarfon and Chachamim on `Kal VaChomer` with `Dayo` (Bava Kamma 25a).
2. `Rov` overrides `Karov` when an object has separated (`kol deparish meruba parish`, Bava Batra 23b),
   while `Kavua` overrides `Rov` (Ketubot 15a).
3. `Sfek Sfeika` independence requirement (Ketubot 9a).
-/

namespace Talmud.Semantics.Sugyot.DayoAndRov

open Talmud.Semantics.MetaRules

/-- `Bava Kamma 25a`: For Tam Keren goring inside the victim's domain, R. Tarfon derives full
damages (`nezek shalem`) because applying `dayo` to `half` would nullify the `kal vachomer`;
Chachamim enforce `dayo` strictly and cap liability at half damages (`chatzi nezek`). -/
theorem rTarfon_vs_chachamim_dayo :
    kerenInVictimDomain .rTarfon .half .full = .full ∧
    kerenInVictimDomain .chachamim .half .full = .half := by
  decide +kernel

/-- `Bava Batra 23b`: When a fledgling is found outside (`isFixedPlace = false`) closer to a
non-kosher/forbidden source (`nearestPermitted = false`) while the majority of sources are permitted
(`majorityPermitted = true`), standard `Rov` rules permitted while `Karov` priority rules forbidden. -/
def rovBeatsKarovCase : EvidenceCase :=
  { isFixedPlace := false
  , majorityPermitted := true
  , nearestPermitted := false }

theorem rov_overrides_karov :
    permittedByEvidence .standardRov rovBeatsKarovCase = true ∧
    permittedByEvidence .karovPriority rovBeatsKarovCase = false := by
  decide +kernel

/-- `Ketubot 15a`: When the doubt occurs at a fixed source (`kavua`, e.g. 9 kosher shops and 1
non-kosher shop), even if both majority and nearest are permitted, Torah doubt rules stringent. -/
theorem kavua_overrides_both_rov_and_karov :
    ∀ r ∈ ([.standardRov, .karovPriority] : List EvidenceRule),
    ∀ m ∈ ([false, true] : List Bool),
    ∀ n ∈ ([false, true] : List Bool),
      permittedByEvidence r ⟨true, m, n⟩ = false := by
  decide +kernel

/-- `Ketubot 9a`: `Sfek Sfeika` permits iff both doubts have a permitted branch and are independent. -/
theorem sfek_sfeika_requires_independence :
    sfekSfeikaPermits ⟨true, true, true⟩ = true ∧
    sfekSfeikaPermits ⟨true, true, false⟩ = false ∧
    sfekSfeikaPermits ⟨true, false, true⟩ = false := by
  decide +kernel

end Talmud.Semantics.Sugyot.DayoAndRov
