import Talmud.Kernel.Basic

/-!
# Semantic Kernel 3: Legal Status Transitions (Tenai, Bereirah, Nedarim)

A closed, decidable model of conditional legal acts (`tenai kaful` / Bnei Gad uBnei Reuven,
Kiddushin 61a, Gittin 74a–75b), retroactive clarification (`bereirah`, Beitzah 37b–38a, Gittin 25a),
and vow cancellation (`hatarah` retroactive vs. `hafarah` prospective, Nedarim 14a, 21b, 77a).
-/

namespace Talmud.Semantics.Status

/-- Four formal properties of a halakhic condition (`tenai`, Kiddushin 61a). -/
structure TenaiForm where
  doubled : Bool          -- Tenai kaful (both positive and negative clauses stated)
  posBeforeNeg : Bool     -- Hen kodem lelav (positive stated before negative)
  condBeforeAct : Bool    -- Tenai kodem lema'aseh (condition stated before the operative act)
  achievable : Bool       -- Davar she'efshar lekaymo (condition is physically possible)
  notAgainstTorah : Bool  -- Not `matneh al mah shekatuv batorah`
  deriving DecidableEq, Repr, Inhabited

/-- Tannaitic dispute on whether `tenai kaful` is mandatory (Kiddushin 61a). -/
inductive TenaiShitta where
  | rMeir                  -- Requires all rules learned from Bnei Gad uBnei Reuven
  | rChaninaBenGamliel     -- Does not require `tenai kaful` (doubling)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a conditional stipulation is halakhically valid. -/
def tenaiValid (s : TenaiShitta) (t : TenaiForm) : Bool :=
  t.achievable && t.notAgainstTorah &&
  match s with
  | .rMeir => t.doubled && t.posBeforeNeg && t.condBeforeAct
  | .rChaninaBenGamliel => true

/-- Legal outcome of a conditional act (`act`) when condition truth value is `condMet`. -/
def conditionalActHolds (s : TenaiShitta) (t : TenaiForm) (condMet : Bool) : Bool :=
  if tenaiValid s t then
    condMet
  else
    -- Invalid condition: `hatenai batel vehama'aseh kayam` (the condition is void, the act stands)
    true

/-- Domain level for `bereirah` (retroactive legal clarification, Beitzah 38a). -/
inductive LawLevel where
  | torah
  | rabbinic
  deriving DecidableEq, Repr, Inhabited

/-- Tannaitic/Amoraic positions on `bereirah` (Gittin 25a, Beitzah 37b–38a). -/
inductive BereirahShitta where
  | yeshBereirah       -- R. Meir / R. Yehudah (in several sugyot): works everywhere
  | einBereirah        -- R. Oshaya / Rava's strict side: fails in Torah law, works in rabbinic law
  | neverBereirah      -- Strictest reading: fails even in rabbinic law
  deriving DecidableEq, Repr, Inhabited

def bereirahValid (s : BereirahShitta) (lvl : LawLevel) : Bool :=
  match s with
  | .yeshBereirah => true
  | .einBereirah => lvl == .rabbinic
  | .neverBereirah => false

/-- Timeline model for vows (`nedarim`): vow taken at t = 0, act done at t = 1, cancellation at t = 2. -/
inductive CancelMode where
  | none
  | hatarah   -- Sage annulment: uproots retroactively from t = 0 (`akar me'ikara`)
  | hafarah   -- Husband/father revocation: cuts off prospectively from t = 2 (`migaz gayiz`)
  deriving DecidableEq, Repr, Inhabited

/-- Whether an act performed at time `actTime` (after vow creation at 0, cancelled at `cancelTime`)
violates the vow. -/
def violatesVow (mode : CancelMode) (cancelTime actTime : Nat) : Bool :=
  match mode with
  | .none => true
  | .hatarah => false                     -- Retroactively uprooted at all times
  | .hafarah => decide (actTime < cancelTime)  -- Violates if done before revocation

end Talmud.Semantics.Status
