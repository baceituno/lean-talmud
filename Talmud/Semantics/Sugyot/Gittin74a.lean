import Talmud.Semantics.Status

/-!
# Verified Sugya 4: Kiddushin 61a, Gittin 25a & 74a, Beitzah 38a, Nedarim 77a (Tenai, Bereirah, Nedarim)

Proves:
1. Exact separation witness between R. Meir and R. Chanina ben Gamliel on `tenai kaful` (Kiddushin 61a).
2. Cross-tractate divergence on `bereirah` between Torah and rabbinic domains (Beitzah 38a, Gittin 25a).
3. Temporal separation between sage annulment (`hatarah`, retroactive) and husband/father revocation
   (`hafarah`, prospective) in Nedarim 77a.
-/

namespace Talmud.Semantics.Sugyot.Gittin74a

open Talmud.Semantics.Status

/-- An undoubled but otherwise proper condition (`tenai she'eino kaful`):
under R. Meir the condition fails so the operative act stands unconditionally (`true`), whereas
under R. Chanina ben Gamliel the condition is valid so when `condMet = false` the act does NOT hold. -/
def undoubledTenai : TenaiForm :=
  { doubled := false
  , posBeforeNeg := true
  , condBeforeAct := true
  , achievable := true
  , notAgainstTorah := true }

theorem rMeir_vs_rChanina_tenai_kaful :
    conditionalActHolds .rMeir undoubledTenai false = true ∧
    conditionalActHolds .rChaninaBenGamliel undoubledTenai false = false := by
  decide +kernel

/-- Under both Tannaim, an impossible condition (`davar she'i efshar lekaymo`, Gittin 84a) is void
and the operative act stands regardless of whether the condition is met. -/
def impossibleTenai : TenaiForm :=
  { doubled := true
  , posBeforeNeg := true
  , condBeforeAct := true
  , achievable := false
  , notAgainstTorah := true }

theorem impossible_tenai_void_all_shittot :
    ∀ s ∈ ([.rMeir, .rChaninaBenGamliel] : List TenaiShitta),
      tenaiValid s impossibleTenai = false ∧
      conditionalActHolds s impossibleTenai false = true := by
  decide +kernel

/-- `Beitzah 38a` / `Gittin 25a`: Under the standard Amoraic compromise (`einBereirah` in Torah law,
`yeshBereirah` in rabbinic law), Torah and rabbinic domains diverge sharply. -/
theorem bereirah_torah_vs_rabbinic :
    bereirahValid .einBereirah .torah = false ∧
    bereirahValid .einBereirah .rabbinic = true ∧
    bereirahValid .yeshBereirah .torah = true ∧
    bereirahValid .neverBereirah .rabbinic = false := by
  decide +kernel

/-- `Nedarim 77a`: Temporal witness separating `hatarah` (`akar me'ikara`, retroactive from t=0)
from `hafarah` (`migaz gayiz`, prospective from t=2). For an act committed at t=1 (after the vow
at t=0 and before cancellation at t=2), `hatarah` leaves no violation while `hafarah` leaves a violation;
for an act at t=3 (after cancellation), neither violates the vow. -/
theorem hatarah_retroactive_vs_hafarah_prospective :
    violatesVow .hatarah 2 1 = false ∧
    violatesVow .hafarah 2 1 = true ∧
    violatesVow .hatarah 2 3 = false ∧
    violatesVow .hafarah 2 3 = false := by
  decide +kernel

end Talmud.Semantics.Sugyot.Gittin74a
