import Talmud.Semantics.Authority

/-!
# Verified Sugya 3: Eduyot 1:5, Avodah Zarah 36a, Gittin 36b, Yevamot 89b–90b (The Talmudic Godel Loophole)

Proves exact necessary and sufficient conditions for a later Beit Din to repeal, suspend, or bypass
an entrenched rabbinic decree or Torah norm across all three Rishonic readings (`rambam`,
`raavadTosafot`, `strictEntrenchment`), including the classic historical cases of:
- R. Yehudah Nesiah repealing the 18-decrees oil ban (`Shemen Shel Nochrim`, Avodah Zarah 36a)
- Hillel's `Prozbul` (`Hefker Beit Din Hefker`, Gittin 36b)
- Permanent active Torah abrogation impossibility (`Yevamot 90b`).
-/

namespace Talmud.Semantics.Sugyot.BeitDinLoophole

open Talmud.Semantics.Authority

/-- Exact necessary and sufficient condition under Rambam (`Hilchot Mamrim` 2:2–3) for permanently
repealing a rabbinic gezeirah: either it failed to spread, or the public cannot endure it, or the
later court is strictly greater in both wisdom and number. -/
theorem rambam_repeal_iff
    (later : CourtRank) (norm : HalakhicNorm)
    (hGeo : norm.source = .rabbinicGezeirah) :
    actionLawful .rambam later norm .permanentRepeal = true ↔
      (norm.spreadToMajority = false ∨
       norm.publicCanEndure = false ∨
       later.strictlyGreater norm.enactingCourt = true) := by
  simp [actionLawful, hGeo, Bool.or_eq_true, or_assoc]

/-- Under ALL three Rishonic readings, NO court of any wisdom or number can permanently repeal a
Torah commandment. -/
theorem no_permanent_torah_repeal
    (r : RepealReading) (later : CourtRank) (norm : HalakhicNorm)
    (hTorah : norm.source = .torah) :
    actionLawful r later norm .permanentRepeal = false := by
  simp [actionLawful, hTorah]

/-- Historical witness 1 (`Avodah Zarah 36a`): The oil decree of Beit Shammai / Beit Hillel
(high rank: wisdom 100, number 71) never spread to the majority of Israel (`spreadToMajority = false`).
Therefore R. Yehudah Nesiah's smaller court (wisdom 60, number 23) lawfully repealed it permanently
under ALL three Rishonic readings. -/
def shammaiHillelCourt : CourtRank := ⟨100, 71⟩
def rYehudahNesiahCourt : CourtRank := ⟨60, 23⟩

def oilDecree : HalakhicNorm :=
  { source := .rabbinicGezeirah
  , enactingCourt := shammaiHillelCourt
  , spreadToMajority := false
  , publicCanEndure := true
  , reasonStillHolds := true
  , monetaryOnly := false }

theorem shemen_shel_nochrim_lawful_all_readings :
    ∀ r ∈ ([.rambam, .raavadTosafot, .strictEntrenchment] : List RepealReading),
      actionLawful r rYehudahNesiahCourt oilDecree .permanentRepeal = true := by
  decide +kernel

/-- Contrast witness: If the oil decree HAD spread to the majority and remained bearable, R. Yehudah
Nesiah's smaller court could NOT permanently repeal it under any reading. -/
def spreadOilDecree : HalakhicNorm := { oilDecree with spreadToMajority := true }

theorem spread_decree_blocks_smaller_court :
    ∀ r ∈ ([.rambam, .raavadTosafot, .strictEntrenchment] : List RepealReading),
      actionLawful r rYehudahNesiahCourt spreadOilDecree .permanentRepeal = false := by
  decide +kernel

/-- Historical witness 2 (`Gittin 36b`, Hillel's `Prozbul`): Even for a Torah-level monetary debt
cancellation, permanent repeal is forbidden, yet monetary expropriation (`hefker beit din hefker`)
is lawful under ALL readings because `monetaryOnly = true`. -/
def shemittatKesafim : HalakhicNorm :=
  { source := .torah
  , enactingCourt := ⟨0, 0⟩
  , spreadToMajority := true
  , publicCanEndure := true
  , reasonStillHolds := true
  , monetaryOnly := true }

theorem prozbul_lawful_via_hefker :
    ∀ r ∈ ([.rambam, .raavadTosafot, .strictEntrenchment] : List RepealReading),
      actionLawful r rYehudahNesiahCourt shemittatKesafim .permanentRepeal = false ∧
      actionLawful r rYehudahNesiahCourt shemittatKesafim .monetaryExpropriation = true := by
  decide +kernel

/-- Rishonic separation witness (`Beitzah 5b`): A spread rabbinic takkanah whose explicit reason
has lapsed (`reasonStillHolds = false`) cannot be permanently repealed by a smaller court under
Rambam, CAN be repealed under Raavad/Tosafot, and cannot under strict entrenchment. -/
def lapsedTakkanah : HalakhicNorm :=
  { source := .rabbinicTakkanah
  , enactingCourt := shammaiHillelCourt
  , spreadToMajority := true
  , publicCanEndure := true
  , reasonStillHolds := false
  , monetaryOnly := false }

theorem rambam_vs_raavad_on_lapsed_reason :
    actionLawful .rambam rYehudahNesiahCourt lapsedTakkanah .permanentRepeal = false ∧
    actionLawful .raavadTosafot rYehudahNesiahCourt lapsedTakkanah .permanentRepeal = true ∧
    actionLawful .strictEntrenchment rYehudahNesiahCourt lapsedTakkanah .permanentRepeal = false := by
  decide +kernel

/-- `Yevamot 90b`: Every norm (Torah or rabbinic) admits a temporary emergency suspension
(`hora'at sha'ah`) or passive suspension (`shev ve'al ta'aseh`), so `hasLawfulBypass` is always true,
even when permanent repeal is closed. -/
theorem every_norm_has_temporary_or_passive_bypass
    (r : RepealReading) (later : CourtRank) (norm : HalakhicNorm) :
    hasLawfulBypass r later norm = true := by
  unfold hasLawfulBypass allActions
  cases h : norm.source <;> simp [actionLawful, h]

end Talmud.Semantics.Sugyot.BeitDinLoophole
