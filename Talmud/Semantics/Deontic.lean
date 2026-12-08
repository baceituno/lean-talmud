import Talmud.Kernel.Basic

/-!
# Semantic Kernel 2: Deontic Norms and Prohibition Layering (Issur Chal Al Issur)

A closed, decidable model of Torah and rabbinic prohibitions, positive-commandment overrides
(`aseh docheh lo ta'aseh`, Yevamot 3b–8a), and prohibition stacking (`ein issur chal al issur`,
`issur kolel`, `issur mosif`, `issur bat achat`, Keritot 14a, Yevamot 32a, Chullin 100b).
-/

namespace Talmud.Semantics.Deontic

/-- Severity tier of a prohibition. -/
inductive Severity where
  | permitted
  | rabbinic
  | torahSimple     -- Standard Lav (lashes)
  | torahDouble     -- Aseh + Lo Ta'aseh
  | torahKaret      -- Excision (Karet)
  | torahCapital    -- Capital offense
  deriving DecidableEq, Repr, Inhabited

def Severity.rank : Severity → Nat
  | .permitted => 0
  | .rabbinic => 1
  | .torahSimple => 2
  | .torahDouble => 3
  | .torahKaret => 4
  | .torahCapital => 5

/-- Tannaitic doctrine on whether a second prohibition can take effect atop an existing one. -/
inductive LayeringShitta where
  | rShimon     -- Strict `ein issur chal al issur`: rejects kolel and mosif (allows only bat achat)
  | chachamim   -- Majority: allows `kolel`, `mosif`, and `bat achat`
  | rYosi       -- Intermediate: allows `mosif` and `bat achat`, disputes broad `kolel` in some cases
  deriving DecidableEq, Repr, Inhabited

/-- Mechanism by which a second prohibition attempts to attach to an already-prohibited object/act. -/
inductive LayerMechanism where
  | plain       -- No broader scope, no added forbidden objects, strictly later in time
  | kolel       -- Inclusive: forbids previously permitted objects alongside the already-prohibited one
  | mosif       -- Extensive: adds a new prohibited use (e.g. benefit) or new class of people
  | batAchat    -- Simultaneous: both prohibitions take effect at the exact same instant
  deriving DecidableEq, Repr, Inhabited

/-- Whether a second Torah prohibition (`second`) takes effect atop an active `first`. -/
def prohibitionTakesEffect
    (shitta : LayeringShitta)
    (first second : Severity)
    (mech : LayerMechanism) : Bool :=
  if first == .permitted then
    second != .permitted
  else if second == .permitted then
    false
  else
    match mech with
    | .batAchat => true
    | .plain => false
    | .mosif =>
      match shitta with
      | .rShimon => false
      | .chachamim => true
      | .rYosi => true
    | .kolel =>
      match shitta with
      | .rShimon => false
      | .chachamim => true
      | .rYosi => false

/-- Can a positive Torah commandment (`aseh`) override a conflicting negative commandment?
Models Yevamot 3b–8a (`aseh docheh lo ta'aseh`). -/
structure OverrideCase where
  simultaneous : Bool     -- Performed at the exact moment of fulfillment (be'idana)
  canFulfillBoth : Bool   -- Possible to satisfy both without conflict
  lavSeverity : Severity
  deriving DecidableEq, Repr, Inhabited

def asehOverridesLav (c : OverrideCase) : Bool :=
  c.simultaneous &&
  !c.canFulfillBoth &&
  match c.lavSeverity with
  | .permitted | .rabbinic | .torahSimple => true
  | .torahDouble | .torahKaret | .torahCapital => false

end Talmud.Semantics.Deontic
