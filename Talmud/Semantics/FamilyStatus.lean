import Talmud.Kernel.Basic

/-!
# Semantic Kernel 11: Family Law, Marriage, Divorce, Yibbum, and Mikveh (Seder Nashim & Niddah)

A closed, decidable model of `Kiddushin` (betrothal modes, perutah minimum, `arayot` vs. `chayavei lavim`,
Kiddushin 2a, 68a), `Get` (lishmah, consent, delivery, Gittin 20a, 24a, 77a), `Yibbum` and `Chalitzah`
(Yevamot 2a–3b), and `Mikveh` immersion validity (Mikvaot 1:7, Pesachim 109a).
-/

namespace Talmud.Semantics.FamilyStatus

/-- Three biblical modes of acquiring Kiddushin (Mishnah Kiddushin 1:1, 2a). -/
inductive KiddushinMode where
  | kesef   -- Money / item of value
  | shtar   -- Legal document
  | biah    -- Cohabitation
  deriving DecidableEq, Repr, Inhabited

/-- Dispute over minimum money required for Kiddushin by `kesef` (Kiddushin 2a). -/
inductive KiddushinShitta where
  | beitHillel  -- 1 perutah
  | beitShammai -- 1 dinar (= 192 perutot)
  deriving DecidableEq, Repr, Inhabited

def minKiddushinPerutot : KiddushinShitta → Nat
  | .beitHillel => 1
  | .beitShammai => 192

/-- Relation barrier between the parties (Kiddushin 68a, Yevamot 49a). -/
inductive RelationBarrier where
  | none
  | chayaveiLavim     -- Simple Torah prohibition (e.g. Kohen + divorcee): Kiddushin takes effect, child is chalal/pagum
  | chayaveiKaret     -- Forbidden incest/adultery (`arayot`, `chayavei karet`/`mitah`): Kiddushin does NOT take effect
  deriving DecidableEq, Repr, Inhabited

structure KiddushinCase where
  mode : KiddushinMode
  valuePerutot : Nat
  twoKosherWitnesses : Bool
  womanConsents : Bool
  barrier : RelationBarrier
  deriving DecidableEq, Repr, Inhabited

inductive KiddushinOutcome where
  | validPermitted
  | validButProhibited  -- `Tofsin`: marriage takes effect and requires a Get, though union is forbidden
  | void                -- `Ein kiddushin tofsin`: marriage is legally null
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate Kiddushin validity (Kiddushin 2a, 65a, 68a). -/
def evaluateKiddushin (s : KiddushinShitta) (c : KiddushinCase) : KiddushinOutcome :=
  let modeOk :=
    match c.mode with
    | .kesef => c.valuePerutot >= minKiddushinPerutot s
    | .shtar | .biah => true
  if !modeOk || !c.twoKosherWitnesses || !c.womanConsents then
    .void
  else
    match c.barrier with
    | .chayaveiKaret => .void
    | .chayaveiLavim => .validButProhibited
    | .none => .validPermitted

/-- Requirements for a valid bill of divorce (`Get`, Gittin 20a, 24a, 77a, 85b). -/
structure GetCase where
  writtenLishmah : Bool        -- Written specifically for this man and this woman (Gittin 24a)
  husbandWilling : Bool        -- Given willingly (`lirtzono`)
  detachedFromGround : Bool    -- Not written on something attached to the ground (`vekatav venatan`)
  deliveredToWifeDomain : Bool -- Placed in her hand or courtyard
  twoKosherWitnesses : Bool    -- Edei chatimah / edei mesirah
  deriving DecidableEq, Repr, Inhabited

def getValid (g : GetCase) : Bool :=
  g.writtenLishmah &&
  g.husbandWilling &&
  g.detachedFromGround &&
  g.deliveredToWifeDomain &&
  g.twoKosherWitnesses

/-- Levirate marriage (`Yibbum`) vs. exemption (`Ervah`, Mishnah Yevamot 1:1, 2a). -/
structure YibbumCase where
  husbandDiedChildless : Bool
  hasPaternalBrother : Bool
  brotherWasAliveBeforeDeath : Bool -- Excludes `eshet achiv shelo hayah be'olamo` (Yevamot 17b)
  wifeIsErvahToBrother : Bool       -- 15 forbidden relatives exempt both her and her co-wife (Yevamot 2a)
  deriving DecidableEq, Repr, Inhabited

inductive YibbumVerdict where
  | notSubject
  | exemptByErvah
  | yibbumOrChalitzahRequired
  deriving DecidableEq, Repr, Inhabited

def evaluateYibbum (c : YibbumCase) : YibbumVerdict :=
  if !c.husbandDiedChildless || !c.hasPaternalBrother || !c.brotherWasAliveBeforeDeath then
    .notSubject
  else if c.wifeIsErvahToBrother then
    .exemptByErvah
  else
    .yibbumOrChalitzahRequired

/-- Mikveh validity for ritual immersion (Niddah, conversion, vessels; Mikvaot 1:7, Pesachim 109a). -/
structure MikvehCase where
  seahVolume : Nat              -- Minimum 40 seah
  naturallyCollected : Bool     -- Not drawn water (`mayim she'uvin`)
  drawnWaterLogsAddedBefore40 : Nat -- 3 logs of drawn water disqualify an incomplete mikveh
  freeOfChatzitzah : Bool       -- No intervening barrier on body/vessel
  completeImmersion : Bool
  deriving DecidableEq, Repr, Inhabited

def mikvehValid (m : MikvehCase) : Bool :=
  m.seahVolume >= 40 &&
  m.naturallyCollected &&
  m.drawnWaterLogsAddedBefore40 < 3 &&
  m.freeOfChatzitzah &&
  m.completeImmersion

/-- Niddah / Zavah purification process (Niddah 66a, SA YD 183, 196):
Minimum wait days (5 Ashkenazi / 4 Sephardi) + `hefsek taharah` + 7 spotless clean days (`shiva neki'im`) + valid mikveh immersion. -/
structure NiddahPurificationCase where
  minimumWaitDaysCompleted : Bool
  hefsekTaharahClean : Bool
  cleanDaysCount : Nat          -- Requires 7 (`shiva neki'im`)
  mikvehImmersionValid : Bool
  deriving DecidableEq, Repr, Inhabited

def niddahPurificationComplete (n : NiddahPurificationCase) : Bool :=
  n.minimumWaitDaysCompleted &&
  n.hefsekTaharahClean &&
  n.cleanDaysCount >= 7 &&
  n.mikvehImmersionValid

/-- Seclusion (`Yichud`, Kiddushin 80b–81a, SA EH 22):
1 man + 1 non-spouse/non-immediate-relative woman is prohibited unless door is open to public (`petach patuach`),
her husband is in town (`ba'alah ba'ir`, with standard conditions), or proper chaperones are present. -/
def yichudPermitted
    (areSpousesOrCloseBloodRelatives : Bool)
    (doorOpenToPublicStreet : Bool)
    (husbandInTownWithAccess : Bool)
    (properChaperonesPresent : Bool) : Bool :=
  areSpousesOrCloseBloodRelatives ||
  doorOpenToPublicStreet ||
  husbandInTownWithAccess ||
  properChaperonesPresent

/-- Biblical Ketubah obligations of a husband (Exodus 21:10, Ketubot 47b–48a, SA EH 69):
Food (`she'er`), clothing (`kesut`), and marital intimacy (`onah`). -/
inductive MaritalObligation where
  | sheErFood
  | kesutClothing
  | onahIntimacy
  | ketubahPayment
  deriving DecidableEq, Repr, Inhabited

/-- Whether a husband can stipulate away a marital obligation at marriage (Ketubot 56a, SA EH 69:6):
Monetary obligations (`she'er`, `kesut`) may be waived by stipulation; bodily intimacy (`onah`) cannot. -/
def canStipulateAwayObligation (ob : MaritalObligation) : Bool :=
  match ob with
  | .sheErFood | .kesutClothing => true
  | .onahIntimacy | .ketubahPayment => false

/-- Agunah testimony leniency (Yevamot 88a, SA EH 17:3): a single credible witness suffices to testify to a husband's death. -/
def agunahTestimonySufficient (credibleWitnessCount : Nat) : Bool :=
  credibleWitnessCount >= 1

/-- Mamzerut rule (Kiddushin 66b, SA EH 4:13):
Applies ONLY to children of biblically forbidden unions (`arayot` carrying karet/death, e.g. married woman's adultery or incest), NOT children of unmarried parents. -/
def childIsMamzer (unionIsKaretOrCapitalArayot : Bool) (eitherParentIsMamzer : Bool) : Bool :=
  unionIsKaretOrCapitalArayot || eitherParentIsMamzer

end Talmud.Semantics.FamilyStatus
