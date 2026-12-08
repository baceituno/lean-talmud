import Talmud.Kernel.Structure

/-!
# Cross-reference records and kernel verification predicates

Every cross-reference from a Babylonian Talmud segment to Tanakh, Mishnah, or another Bavli segment
is recorded as a `Ref` and verified against the canonical subdivision trees (`BavliLoc.validIn`,
`MishnahLoc.validIn`, `TanakhLoc.validIn`).
-/

namespace Talmud

/-- Category of a cross-reference originating in the Babylonian Talmud. -/
inductive LinkKind where
  | mesoratHashas     -- Parallel sugya or cross-reference inside Bavli
  | mishnahInTalmud   -- Direct structural link to the Mishnah being commented on
  | mishnahQuote      -- Citation of a Mishnah from another chapter or tractate
  | tanakhQuote       -- Scriptural prooftext or citation from Tanakh
  | bavliLink         -- Other Bavli-to-Bavli citation
  deriving DecidableEq, Repr, Inhabited

/-- A single typed cross-reference from a Bavli segment (`srcAmud`, `srcSeg`) to `target`. -/
structure Ref where
  srcAmud : Nat
  srcSeg : Nat
  kind : LinkKind
  target : RefTarget
  deriving DecidableEq, Repr, Inhabited

/-- Decidable check that a `Ref`'s source exists in `srcTree` and its target exists in the global index. -/
def Ref.valid
    (srcTract : Tractate)
    (bavliTree : Tractate → NatTree)
    (mishnahTree : MishnahTractate → NatTree)
    (tanakhTree : TanakhBook → NatTree)
    (r : Ref) : Bool :=
  let srcOk := BavliLoc.validIn (bavliTree srcTract) ⟨srcTract, r.srcAmud, r.srcSeg⟩
  let dstOk := match r.target with
    | .bavli loc => loc.validIn (bavliTree loc.tractate)
    | .mishnah loc => loc.validIn (mishnahTree loc.tractate)
    | .tanakh loc => loc.validIn (tanakhTree loc.book)
  srcOk && dstOk

/-- Batch check for a list of references in one tractate. -/
def refsAllValid
    (srcTract : Tractate)
    (bavliTree : Tractate → NatTree)
    (mishnahTree : MishnahTractate → NatTree)
    (tanakhTree : TanakhBook → NatTree)
    (rs : List Ref) : Bool :=
  rs.all (Ref.valid srcTract bavliTree mishnahTree tanakhTree)

end Talmud
