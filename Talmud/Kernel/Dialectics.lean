import Talmud.Kernel.Structure

/-!
# Dialectical structure of the Babylonian Talmud

Every tractate's text is audited for canonical Aramaic and Hebrew dialectical markers (Mishnah
openings, Gemara transitions, Beraita introductions, formal objections, refutations, resolutions,
unresolved questions, disputes, and explicit halakhic rulings), with every recorded occurrence
pinned to its exact `(amudIdx, seg)` coordinate and proved to sit inside an existing segment.
-/

namespace Talmud

/-- Canonical dialectical move identified by explicit Aramaic/Hebrew structural terminology. -/
inductive MoveKind where
  | mishnah        -- מתני׳
  | gemara         -- גמ׳
  | beraita        -- תנו רבנן / תניא / תני חדא / תניא אידך
  | kushya         -- מיתיבי / איתיביה / ורמינהו / מתקיף לה / מחקיף לה / קשיא
  | terutz         -- לא קשיא / תרגמא / הכא במאי עסקינן / שאני התם / לעולם
  | teyuvta        -- תיובתא (formal refutation)
  | teiku          -- תיקו (explicitly unresolved question)
  | machloket      -- איתמר / פליגי / מחלוקת
  | halakha        -- והלכתא / הלכה כ...
  | prooftext      -- שנאמר / דכתיב / תלמוד לומר
  deriving DecidableEq, Repr, Inhabited

/-- A single verified dialectical move occurrence at `(amudIdx, seg)`. -/
structure MoveHit where
  amudIdx : Nat
  seg : Nat
  kind : MoveKind
  deriving DecidableEq, Repr, Inhabited

/-- Exact dialectical census for one tractate. -/
structure DialecticsSummary where
  tractate : Tractate
  mishnah : Nat
  gemara : Nat
  beraita : Nat
  kushya : Nat
  terutz : Nat
  teyuvta : Nat
  teiku : Nat
  machloket : Nat
  halakha : Nat
  prooftext : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Check that every recorded `MoveHit` sits on a valid segment of the tractate. -/
def hitsAllValid (t : Tractate) (tree : NatTree) (hits : List MoveHit) : Bool :=
  hits.all fun h => BavliLoc.validIn tree ⟨t, h.amudIdx, h.seg⟩

end Talmud
