import Talmud.Kernel.Basic

/-!
# Semantic Kernel 5: Halakhic Inference and Evidence Meta-Rules (Dayo, Rov, Karov, Sfek Sfeika)

A closed, decidable model of:
1. `Kal VaChomer` (a fortiori inference) bounded by `Dayo` (Bava Kamma 25a: R. Tarfon vs. Chachamim
   on goring in the victim's domain).
2. `Rov` vs. `Karov` and `Kavua` (Bava Batra 23b, Ketubot 15a).
3. `Sfek Sfeika` (double doubt resolution, Ketubot 9a).
-/

namespace Talmud.Semantics.MetaRules

/-- Payment tier in Bava Kamma 25a (`keren` in victim's domain). -/
inductive PenaltyTier where
  | exempt
  | half
  | full
  deriving DecidableEq, Repr, Inhabited

/-- Doctrine on `Dayo lavo min hadin lihyot kanidon` (Bava Kamma 25a). -/
inductive DayoShitta where
  | rTarfon    -- Does not apply `dayo` when it would render the `kal vachomer` completely redundant
  | chachamim  -- Applies `dayo` strictly even when it neutralizes the `kal vachomer`
  deriving DecidableEq, Repr, Inhabited

/-- Formalizes the Bava Kamma 25a debate:
- Premise 1: Shen/Regel is `exempt` in public domain, `full` in victim domain.
- Premise 2: Tam Keren is `half` in public domain (strictly stricter than Shen/Regel in public domain).
- Target: What does Tam Keren pay in victim domain?
  - Uncapped `kal vachomer` suggests `full`.
  - `Dayo` caps the conclusion at the source premise's penalty (`half` from Keren in public domain,
    or `full` if derived from Shen/Regel's `full`, depending on direction).
  - R. Tarfon's first `kal vachomer` (from Shen/Regel in victim domain = `full`, noting Keren > Shen/Regel
    in public domain) gets capped by `dayo` to `half`, which Keren ALREADY pays — making the inference
    vacuous! So R. Tarfon drops `dayo` when `dayo` makes the inference vacuous; Chachamim enforce `dayo`
    unconditionally. -/
def kerenInVictimDomain (s : DayoShitta) (baseInPublic uncapped : PenaltyTier) : PenaltyTier :=
  match s with
  | .chachamim => baseInPublic  -- Dayo strictly caps at `half`
  | .rTarfon =>
    -- If capping at `baseInPublic` yields no gain over what is already known (`half`), drop `dayo`
    if baseInPublic == .half then uncapped else baseInPublic

/-- Origin of an unidentified object for `Rov` / `Karov` / `Kavua` (Bava Batra 23b, Ketubot 15a). -/
structure EvidenceCase where
  isFixedPlace : Bool    -- `Kavua`: doubt arose at the fixed source (treated as 50/50)
  majorityPermitted : Bool  -- `Rov`: majority of sources are permitted
  nearestPermitted : Bool   -- `Karov`: nearest source is permitted
  deriving DecidableEq, Repr, Inhabited

/-- Resolution doctrine for `Rov` vs. `Karov` (Bava Batra 23b). -/
inductive EvidenceRule where
  | standardRov    -- `Kavua` -> 50/50 (stringent on Torah); else `Rov` beats `Karov`
  | karovPriority  -- Counterfactual baseline where `Karov` overrides `Rov`
  deriving DecidableEq, Repr, Inhabited

/-- Whether an object of uncertain status is treated as permitted under Torah doubt (`safek de'oraita lechumra`). -/
def permittedByEvidence (r : EvidenceRule) (c : EvidenceCase) : Bool :=
  if c.isFixedPlace then
    false  -- Kol kavua kemechetzah al mechetzah dami -> stringent in Torah law (Ketubot 15a)
  else
    match r with
    | .standardRov => c.majorityPermitted
    | .karovPriority => c.nearestPermitted

/-- Double doubt (`sfek sfeika`, Ketubot 9a): permitted when two independent doubts each have a
permitted branch, even if each single doubt alone would be stringent. -/
structure DoubleDoubt where
  doubt1HasPermittedBranch : Bool
  doubt2HasPermittedBranch : Bool
  independent : Bool
  deriving DecidableEq, Repr, Inhabited

def sfekSfeikaPermits (d : DoubleDoubt) : Bool :=
  d.doubt1HasPermittedBranch && d.doubt2HasPermittedBranch && d.independent

end Talmud.Semantics.MetaRules
