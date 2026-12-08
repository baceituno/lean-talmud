import Talmud.Semantics.Liability

/-!
# Verified Sugya 1: Bava Kamma 2a–6a, 15b, 22b (Four Avot Nezikin & Lo Harei Zeh KeHarei Zeh)

Machine-checks the central formal arguments of the opening sugya of Bava Kamma:
1. Independence of the property tort categories (`Lo Harei Zeh KeHarei Zeh`): no tort archetype
   has the same structural profile as any other.
2. Behavioral separation across domains, warning statuses, and damaged objects.
3. Exact coverage difference between Rav (`Mav'eh = Adam`) and Shmuel (`Mav'eh = Shen`, Bava Kamma 3b).
4. `Kim lei bederabbah mineih` override across Bava Kamma 22b and Ketubot 30a.
-/

namespace Talmud.Semantics.Sugyot.BavaKamma2a

open Talmud.Semantics.Liability

/-- Every property tort category (`keren`, `shen`, `regel`, `bor`, `esh`) has a unique structural
profile in the Gemara's `Tzad Hashaveh` feature matrix (Bava Kamma 3b–6a). -/
theorem lo_harei_zeh_keharei_zeh : allProfilesDistinct = true := by
  decide +kernel

/-- Every pair of distinct property torts differs on at least one structural property. -/
theorem pairwise_profile_independence :
    ∀ a ∈ propertyTorts, ∀ b ∈ propertyTorts,
      a ≠ b → hasUniqueFeatureAgainst a b = true := by
  decide +kernel

/-- Keren, Bor, Esh, and Shen/Regel are pairwise behaviorally distinct on actual payment outcomes. -/
theorem keren_distinct_from_shen : behaviorallyDistinct .keren .shen = true := by decide +kernel
theorem keren_distinct_from_bor  : behaviorallyDistinct .keren .bor  = true := by decide +kernel
theorem keren_distinct_from_esh  : behaviorallyDistinct .keren .esh  = true := by decide +kernel
theorem bor_distinct_from_esh    : behaviorallyDistinct .bor   .esh  = true := by decide +kernel
theorem bor_distinct_from_shen   : behaviorallyDistinct .bor   .shen = true := by decide +kernel
theorem esh_distinct_from_shen   : behaviorallyDistinct .esh   .shen = true := by decide +kernel

/-- Shen and Regel share identical payment outcomes across all (domain, status, object) triples,
which is why Bava Kamma 3b asks why both must be stated and separates them by `benefitFromDamage`
(`yesh hana'ah lehezeikan`) rather than payment schedule. -/
theorem shen_regel_same_payments : behaviorallyDistinct .shen .regel = false := by
  decide +kernel

theorem shen_regel_separated_by_benefit :
    (profileOf .shen).benefitFromDamage = true ∧ (profileOf .regel).benefitFromDamage = false := by
  decide +kernel

/-- Under Rav (`Mav'eh = Adam`), the four Mishnah Avot cover all 6 tort categories (`keren`, `shen`,
`regel`, `bor`, `esh`, `adam`). Under Shmuel (`Mav'eh = Shen`), they cover all 5 property torts
and omit `adam`. -/
def allCovered (r : MavehReading) : List TortCategory :=
  ([.shor, .bor, .maveh, .hever] : List MishnahAv).flatMap (avCovers r)

theorem rav_covers_adam : .adam ∈ allCovered .rav := by decide +kernel
theorem shmuel_omits_adam : .adam ∉ allCovered .shmuel := by decide +kernel

theorem both_cover_all_property_torts :
    ∀ t ∈ propertyTorts, t ∈ allCovered .rav ∧ t ∈ allCovered .shmuel := by
  decide +kernel

/-- `Kim lei bederabbah mineih` (Ketubot 30a, Bava Kamma 22b): any tort committed simultaneously
with a capital offense yields monetary exemption across every tort category, domain, status, and object. -/
theorem kim_lei_overrides_all_torts :
    ∀ c ∈ ([.keren, .shen, .regel, .bor, .esh, .adam] : List TortCategory),
    ∀ d ∈ allDomains,
    ∀ s ∈ allStatuses,
    ∀ o ∈ allObjects,
      computePayment ⟨c, d, s, o, true⟩ = .exempt := by
  decide +kernel

end Talmud.Semantics.Sugyot.BavaKamma2a
