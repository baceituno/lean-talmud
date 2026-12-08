import Talmud.Kernel.Basic

/-!
# Semantic Kernel 4: Rabbinic Court Authority and Self-Amendment (The Talmudic Godel Loophole)

Direct halakhic counterpart to `Godel/Kernel/Semantics.lean`. Models the Talmud's meta-rules on
whether a later Beit Din can repeal, suspend, or bypass an entrenched decree or Torah norm across
Eduyot 1:5, Avodah Zarah 36a–37a, Gittin 36b, Yevamot 89b–90b, and Bava Batra 60b.
-/

namespace Talmud.Semantics.Authority

/-- Origin of a legal norm. -/
inductive NormSource where
  | torah
  | rabbinicGezeirah   -- Protective fence
  | rabbinicTakkanah   -- Enactment / ordinance
  deriving DecidableEq, Repr, Inhabited

/-- Rank of a Beit Din measured by wisdom (`chochmah`) and number (`minyan`), Eduyot 1:5. -/
structure CourtRank where
  wisdom : Nat
  number : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Strictly greater in both wisdom and number (`gadol mimenu bechochmah uveminyan`). -/
def CourtRank.strictlyGreater (c1 c2 : CourtRank) : Bool :=
  c2.wisdom < c1.wisdom && c2.number < c1.number

/-- A live legal norm and its historical/sociological properties. -/
structure HalakhicNorm where
  source : NormSource
  enactingCourt : CourtRank
  spreadToMajority : Bool   -- Pashtah bechol Yisrael (Avodah Zarah 36a)
  publicCanEndure : Bool    -- Rov hatzibur yecholin la'amod bah (Bava Batra 60b)
  reasonStillHolds : Bool   -- Whether the original ta'am still applies (Beitzah 5b)
  monetaryOnly : Bool       -- Falls under hefker beit din hefker (Gittin 36b)
  deriving DecidableEq, Repr, Inhabited

/-- Legal action attempted by a later court. -/
inductive CourtAction where
  | permanentRepeal          -- Permanently abolish the norm
  | passiveSuspension        -- Shev ve'al ta'aseh (Yevamot 90a)
  | emergencySuspension      -- Hora'at sha'ah: temporary active override (Yevamot 90b)
  | monetaryExpropriation    -- Hefker beit din hefker (Gittin 36b)
  deriving DecidableEq, Repr, Inhabited

/-- Three classical Rishonic readings of rabbinic entrenchment (analogous to `Godel.Reading`). -/
inductive RepealReading where
  | rambam              -- Hilchot Mamrim 2:2–3: requires strictlyGreater even if reason lapsed, unless unspread/unbearable
  | raavadTosafot       -- Beitzah 5b: lapsed explicit reason also opens repeal for a rabbinic takkanah
  | strictEntrenchment  -- Once spread and bearable, no permanent repeal even by a larger court
  deriving DecidableEq, Repr, Inhabited

/-- Whether `laterCourt` may lawfully execute `act` against `norm` under interpretive `reading`. -/
def actionLawful
    (reading : RepealReading)
    (laterCourt : CourtRank)
    (norm : HalakhicNorm)
    (act : CourtAction) : Bool :=
  match norm.source with
  | .torah =>
    match act with
    | .permanentRepeal => false
    | .passiveSuspension => true
    | .emergencySuspension => true
    | .monetaryExpropriation => norm.monetaryOnly
  | .rabbinicGezeirah | .rabbinicTakkanah =>
    match act with
    | .passiveSuspension => true
    | .emergencySuspension => true
    | .monetaryExpropriation => norm.monetaryOnly
    | .permanentRepeal =>
      if !norm.spreadToMajority || !norm.publicCanEndure then
        true  -- Avodah Zarah 36a (lo pashtah) / Bava Batra 60b (ein rov hatzibur yecholin la'amod bah)
      else
        match reading with
        | .rambam => laterCourt.strictlyGreater norm.enactingCourt
        | .raavadTosafot =>
          laterCourt.strictlyGreater norm.enactingCourt ||
          (norm.source == .rabbinicTakkanah && !norm.reasonStillHolds)
        | .strictEntrenchment => false

/-- Can `laterCourt` neutralize or bypass `norm` by *some* lawful action? -/
def allActions : List CourtAction :=
  [.permanentRepeal, .passiveSuspension, .emergencySuspension, .monetaryExpropriation]

def hasLawfulBypass (reading : RepealReading) (laterCourt : CourtRank) (norm : HalakhicNorm) : Bool :=
  allActions.any (actionLawful reading laterCourt norm)

end Talmud.Semantics.Authority
