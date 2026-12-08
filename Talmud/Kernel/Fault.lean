import Talmud.Kernel.Structure

/-!
# Structural, citation, and dialectical anomalies (Faults)

Modeled on `UsLaw/Kernel/Fault.lean`, every anomaly discovered across the 37 tractates carries
both its logical `FaultKind` and its `Evidence` (separating kernel-proved structural/reference
facts from marker-verified dialectical gaps).
-/

namespace Talmud

inductive FaultFamily where
  | structure   -- Pagination gaps, non-standard start folio, empty amudim
  | reference   -- Dangling or out-of-range cross-references in the link graph
  | dialectics  -- Explicitly unresolved questions (teiku), decisive refutations (teyuvta)
  | coverage    -- Mishnah sections without a mapped Gemara segment in Bavli
  deriving DecidableEq, Repr, Inhabited

inductive FaultKind where
  | emptyAmudInSpan      -- An amud inside `[firstAmud, lastAmud]` with 0 Gemara segments (e.g. Nazir 33b)
  | nonStandardStart     -- Tractate does not begin at daf 2a (e.g. Tamid starts at 25b)
  | danglingBavliRef     -- Citation to a Bavli segment outside its tractate's valid bounds
  | danglingMishnahRef   -- Citation to a Mishnah chapter/mishnah outside canonical bounds
  | danglingTanakhRef    -- Citation to a Tanakh chapter/verse outside canonical bounds
  | unmappedMishnah      -- A Mishnah in a Bavli tractate's corresponding Mishnah not linked to any Bavli segment
  | openTeiku            -- Explicit `תיקו` leaving a legal question unresolved in the Gemara
  | decisiveTeyuvta      -- Explicit `תיובתא` refuting an Amoraic position
  deriving DecidableEq, Repr, Inhabited

def FaultKind.family : FaultKind → FaultFamily
  | .emptyAmudInSpan | .nonStandardStart => .structure
  | .danglingBavliRef | .danglingMishnahRef | .danglingTanakhRef => .reference
  | .openTeiku | .decisiveTeyuvta => .dialectics
  | .unmappedMishnah => .coverage

inductive Evidence where
  | provedStructure   -- Verified directly against the tractate's exact subdivision array in Lean's kernel
  | provedReference   -- Verified directly against the canonical Tanakh/Mishnah/Bavli index trees
  | provedTextMarker  -- Verified against exact Aramaic/Hebrew marker extraction on a valid segment
  deriving DecidableEq, Repr, Inhabited

/-- A single recorded fault or open dialectical gap pinned to its tractate and coordinate. -/
structure Fault where
  tractate : Tractate
  amudIdx : Nat
  seg : Nat
  kind : FaultKind
  evidence : Evidence
  deriving DecidableEq, Repr, Inhabited

/-- Check that every segment-level fault sits on a valid segment (structure-level faults have `seg = 0`). -/
def Fault.locOk (tree : NatTree) (f : Fault) : Bool :=
  if f.seg == 0 then true
  else BavliLoc.validIn tree ⟨f.tractate, f.amudIdx, f.seg⟩

end Talmud
