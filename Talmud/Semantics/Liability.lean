import Talmud.Kernel.Basic

/-!
# Semantic Kernel 1: Tort Liability and the Four Avot Nezikin (Seder Nezikin)

A closed, decidable, string-free model of tort categories, payment rules, domains, and structural
properties from Bava Kamma chapters 1–2 (2a–26a) and Ketubot 30a (`kim lei bederabbah mineih`).
Every theorem is decided directly by Lean's kernel (`decide +kernel`).
-/

namespace Talmud.Semantics.Liability

/-- Primary tort archetypes discussed in Bava Kamma 2a–6b. -/
inductive TortCategory where
  | keren   -- Goring / unusual animal aggression
  | shen    -- Eating / consumption for benefit
  | regel   -- Trampling in normal walking
  | bor     -- Stationary pit / obstacle in public domain
  | esh     -- Fire spread by external force (wind)
  | adam    -- Direct human tortfeasor (Rav's reading of Mav'eh)
  deriving DecidableEq, Repr, Inhabited

/-- The four Mishnah Bava Kamma 1:1 categories (2a). -/
inductive MishnahAv where
  | shor
  | bor
  | maveh
  | hever
  deriving DecidableEq, Repr, Inhabited

/-- Rav vs. Shmuel on the meaning of `Mav'eh` in Mishnah Bava Kamma 1:1 (3b). -/
inductive MavehReading where
  | rav     -- Mav'eh = Adam (human); Shor covers Keren, Shen, Regel
  | shmuel  -- Mav'eh = Shen (eating); Shor covers Regel (and Keren)
  deriving DecidableEq, Repr, Inhabited

/-- Which concrete tort categories each Mishnah Av maps to under Rav vs. Shmuel. -/
def avCovers (r : MavehReading) : MishnahAv → List TortCategory
  | .shor => match r with
    | .rav => [.keren, .shen, .regel]
    | .shmuel => [.keren, .regel]
  | .bor => [.bor]
  | .maveh => match r with
    | .rav => [.adam]
    | .shmuel => [.shen]
  | .hever => [.esh]

/-- Structural profile of a tort category used in the Gemara's `Tzad Hashaveh` and
`Lo Harei Zeh KeHarei Zeh` independence proofs (Bava Kamma 3b–6a). -/
structure TortProfile where
  isAlive : Bool             -- Has life force (ruach chaim)
  propensityFromStart : Bool -- Naturally prone to damage from the outset (mu'ad mitechilato)
  movesToDamage : Bool       -- Travels to cause damage (holchim umazikin)
  needsExternalForce : Bool  -- Requires external force such as wind (koach acher me'orav bo)
  benefitFromDamage : Bool   -- Tortfeasor derives physical benefit (yesh hana'ah lehezeikan)
  exemptInPublic : Bool      -- Exempt in public domain (patur birshut harabim)
  exemptForVessels : Bool    -- Exempt for inanimate utensils (patur al hakeilim)
  deriving DecidableEq, Repr, Inhabited

def profileOf : TortCategory → TortProfile
  | .keren => ⟨true,  false, true,  false, false, false, false⟩
  | .shen  => ⟨true,  true,  true,  false, true,  true,  false⟩
  | .regel => ⟨true,  true,  true,  false, false, true,  false⟩
  | .bor   => ⟨false, true,  false, false, false, false, true⟩
  | .esh   => ⟨false, true,  true,  true,  false, false, false⟩
  | .adam  => ⟨true,  true,  true,  false, false, false, false⟩

/-- Location where damage occurs. -/
inductive Domain where
  | publicDomain   -- Reshut HaRabim
  | victimDomain   -- Reshut HaNizak
  deriving DecidableEq, Repr, Inhabited

/-- Prior warning status for Keren (Bava Kamma 15b, 23b). -/
inductive WarningStatus where
  | tam    -- First 3 occurrences
  | muad   -- Forewarned (4th occurrence onward)
  deriving DecidableEq, Repr, Inhabited

/-- Object damaged. -/
inductive DamagedObject where
  | animalOrProduce
  | vessel          -- Keilim (exempt in Bor, Bava Kamma 5b)
  | hiddenItem      -- Tamun (exempt in Esh according to R. Yehudah, Bava Kamma 61b)
  deriving DecidableEq, Repr, Inhabited

/-- Payment obligation. -/
inductive Payment where
  | exempt
  | halfFromBody    -- Chatzi nezek migufah
  | fullFromBest    -- Nezek shalem min ha'aliyah
  deriving DecidableEq, Repr, Inhabited

/-- Whether the act simultaneously carries a capital offense (for `kim lei bederabbah mineih`). -/
structure TortCase where
  cat : TortCategory
  domain : Domain
  status : WarningStatus
  obj : DamagedObject
  simultaneousCapital : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Exact halakhic payment function according to standard Bavli rules (Seder Nezikin). -/
def computePayment (c : TortCase) : Payment :=
  if c.simultaneousCapital then
    .exempt  -- Kim lei bederabbah mineih (Ketubot 30a, Bava Kamma 22b)
  else
    match c.cat with
    | .keren =>
      match c.status with
      | .tam => .halfFromBody
      | .muad => .fullFromBest
    | .shen | .regel =>
      match c.domain with
      | .publicDomain => .exempt
      | .victimDomain => .fullFromBest
    | .bor =>
      match c.obj with
      | .vessel => .exempt
      | _ => .fullFromBest
    | .esh =>
      match c.obj with
      | .hiddenItem => .exempt
      | _ => .fullFromBest
    | .adam => .fullFromBest

/-- Two tort categories have distinct halakhic payment behavior on at least one concrete `TortCase`. -/
def allDomains : List Domain := [.publicDomain, .victimDomain]
def allStatuses : List WarningStatus := [.tam, .muad]
def allObjects : List DamagedObject := [.animalOrProduce, .vessel, .hiddenItem]

def behaviorallyDistinct (a b : TortCategory) : Bool :=
  allDomains.any fun d =>
    allStatuses.any fun s =>
      allObjects.any fun o =>
        computePayment ⟨a, d, s, o, false⟩ != computePayment ⟨b, d, s, o, false⟩

/-- All non-human animal/property torts in Bava Kamma ch. 1. -/
def propertyTorts : List TortCategory := [.keren, .shen, .regel, .bor, .esh]

/-- Every property tort has a distinct structural profile from every other property tort. -/
def allProfilesDistinct : Bool :=
  propertyTorts.all fun a =>
    propertyTorts.all fun b =>
      a == b || profileOf a != profileOf b

/-- One tort `a` is *strictly dominated* by another `b` on stringency flags if `b` is at least as
lenient (fewer exemptions / same or stronger propensity) on every feature. Showing no category
reduces to another captures the Gemara's `Lo Harei Zeh KeHarei Zeh` independence argument. -/
def hasUniqueFeatureAgainst (a b : TortCategory) : Bool :=
  let pa := profileOf a
  let pb := profileOf b
  (pa.isAlive != pb.isAlive) ||
  (pa.propensityFromStart != pb.propensityFromStart) ||
  (pa.movesToDamage != pb.movesToDamage) ||
  (pa.needsExternalForce != pb.needsExternalForce) ||
  (pa.benefitFromDamage != pb.benefitFromDamage) ||
  (pa.exemptInPublic != pb.exemptInPublic) ||
  (pa.exemptForVessels != pb.exemptForVessels)

end Talmud.Semantics.Liability
