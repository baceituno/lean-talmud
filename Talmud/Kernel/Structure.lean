import Talmud.Kernel.Basic

/-!
# Structural representation and decidable validity predicates

Every book of Tanakh, every tractate of Mishnah, and every tractate of the Babylonian Talmud is
represented by its exact subdivision counts. A balanced `NatTree` provides O(log n) lookup inside
Lean's kernel so that tens of thousands of cross-reference validity theorems reduce in milliseconds.
-/

namespace Talmud

/-- Compact balanced BST mapping a 0-based or 1-based coordinate index to a subdivision count. -/
inductive NatTree where
  | leaf
  | node (key : Nat) (val : Nat) (left : NatTree) (right : NatTree)
  deriving DecidableEq, Repr, Inhabited

def NatTree.getD : NatTree → Nat → Nat
  | .leaf, _ => 0
  | .node k v l r, x =>
    if x < k then l.getD x
    else if k < x then r.getD x
    else v

def NatTree.ofSortedAux : Array (Nat × Nat) → Nat → Nat → Nat → NatTree
  | _, _, _, 0 => .leaf
  | arr, lo, hi, fuel + 1 =>
    if lo ≥ hi then .leaf
    else
      let mid := lo + (hi - lo) / 2
      let (k, v) := arr.getD mid (0, 0)
      .node k v (ofSortedAux arr lo mid fuel) (ofSortedAux arr (mid + 1) hi fuel)

/-- Build a balanced `NatTree` from a list of `(index, count)` pairs sorted by `index`. -/
def NatTree.ofCounts (counts : List Nat) : NatTree :=
  let pairs := counts.zipIdx.map (fun (v, i) => (i, v)) |>.toArray
  ofSortedAux pairs 0 pairs.size (pairs.size + 1)

/-- Structural metadata for one Babylonian Talmud tractate. -/
structure TractateShape where
  tractate : Tractate
  /-- Exact segment count at each Sefaria `amudIdx` (0 for unused indices such as 0, 1, or Nazir 33b). -/
  amudSegCounts : List Nat
  /-- First non-empty `amudIdx` (2 = daf 2a for every tractate except Tamid, which starts at 49 = 25b). -/
  firstAmud : Nat
  /-- Last non-empty `amudIdx`. -/
  lastAmud : Nat
  /-- Total non-empty amudim in the tractate. -/
  nonEmptyAmudim : Nat
  /-- Total text segments in the tractate. -/
  totalSegments : Nat
  /-- Total words in the primary Hebrew/Aramaic text. -/
  totalWords : Nat
  deriving DecidableEq, Repr, Inhabited

def TractateShape.countNonEmpty (s : TractateShape) : Nat :=
  s.amudSegCounts.foldl (fun acc n => if n > 0 then acc + 1 else acc) 0

def TractateShape.sumSegments (s : TractateShape) : Nat :=
  s.amudSegCounts.foldl (· + ·) 0

def TractateShape.gapsInSpan (s : TractateShape) : List Nat :=
  s.amudSegCounts.zipIdx.filterMap fun (n, i) =>
    if s.firstAmud ≤ i && i ≤ s.lastAmud && n == 0 then some i else none

/-- Structural consistency check proved per tractate in Lean's kernel. -/
def TractateShape.consistent (s : TractateShape) : Bool :=
  s.countNonEmpty == s.nonEmptyAmudim &&
  s.sumSegments == s.totalSegments &&
  s.firstAmud ≤ s.lastAmud &&
  s.amudSegCounts.getD s.firstAmud 0 > 0 &&
  s.amudSegCounts.getD s.lastAmud 0 > 0 &&
  s.totalSegments > 0

/-- Whether a `BavliLoc` names an existing segment given a tractate's `NatTree` of amud lengths. -/
def BavliLoc.validIn (tree : NatTree) (loc : BavliLoc) : Bool :=
  let n := tree.getD loc.amudIdx
  1 ≤ loc.seg && loc.seg ≤ n

/-- Whether a `MishnahLoc` names an existing mishnah given a tractate's chapter-length tree (1-based chapter). -/
def MishnahLoc.validIn (tree : NatTree) (loc : MishnahLoc) : Bool :=
  1 ≤ loc.chapter &&
  let n := tree.getD (loc.chapter - 1)
  1 ≤ loc.mishnah && loc.mishnah ≤ n

/-- Whether a `TanakhLoc` names an existing verse given a book's chapter-length tree (1-based chapter). -/
def TanakhLoc.validIn (tree : NatTree) (loc : TanakhLoc) : Bool :=
  1 ≤ loc.chapter &&
  let n := tree.getD (loc.chapter - 1)
  1 ≤ loc.verse && loc.verse ≤ n

end Talmud
