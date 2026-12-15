import Talmud.Kernel.Basic

/-!
# Semantic Kernel 13: Agricultural Gifts, Temple Sacrifices, and Ritual Purity (Zeraim, Kodashim, Tahorot)

A closed, decidable model of Land-of-Israel agricultural laws (`Terumah`, `Ma'aser`, `Orlah`,
`Shemittah`), Temple sacrifice validity (`Kodshei Kodashim` vs. `Kodashim Kalim`, `Pigul`, `Notar`,
Zevachim 2a, 29b, 47a), and the exact `Tumah` / `Taharah` transmission lattice across persons,
vessels, Chullin, Terumah, and Kodesh (Pesachim 14a, Sotah 29a, Mishnah Tahorot 2:2–7).
-/

namespace Talmud.Semantics.TempleAndPurity

/-- Agricultural produce specification for Terumah and Ma'aser (Terumot, Ma'asrot, Kiddushin 36b). -/
structure ProduceCase where
  inLandOfIsrael : Bool
  grownFromGround : Bool
  edibleHumanFood : Bool
  ownedNotOwnerlessHefker : Bool
  finishedProcessing : Bool
  isShemittahProduce : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Whether produce is biblically obligated in Terumah and Ma'aser. -/
def obligatedInTerumahMaaser (p : ProduceCase) : Bool :=
  p.inLandOfIsrael &&
  p.grownFromGround &&
  p.edibleHumanFood &&
  p.ownedNotOwnerlessHefker &&
  p.finishedProcessing &&
  !p.isShemittahProduce

/-- Orlah / Neta Revai status of tree fruit by year since planting (Leviticus 19:23–25, Kiddushin 38b).
Note: Orlah applies even OUTSIDE the Land of Israel (`halakha leMoshe miSinai`). -/
inductive TreeFruitStatus where
  | orlahForbiddenBenefit  -- Years 1–3
  | netaRevaiRedeemable    -- Year 4
  | ordinaryPermitted      -- Year 5+
  deriving DecidableEq, Repr, Inhabited

def treeFruitStatus (yearSincePlanting : Nat) : TreeFruitStatus :=
  if yearSincePlanting <= 3 then
    .orlahForbiddenBenefit
  else if yearSincePlanting == 4 then
    .netaRevaiRedeemable
  else
    .ordinaryPermitted

/-- Temple sacrifice classes (Mishnah Zevachim 5:1–8, 47a–56b). -/
inductive KorbanClass where
  | kodsheiKodashim  -- Olah, Chatat, Asham, Zivchei Shalmei Tzibur (slaughtered strictly in north)
  | kodashimKalim    -- Shelamim, Todah, Bechor, Ma'aser, Pesach (slaughtered anywhere in courtyard)
  deriving DecidableEq, Repr, Inhabited

inductive SlaughterLocation where
  | northOfAltar
  | otherCourtyard
  | outsideTemple
  deriving DecidableEq, Repr, Inhabited

inductive KorbanVerdict where
  | valid
  | invalidPasul  -- Disqualified (e.g. wrong location, blemish, wrong-place intent)
  | pigulKaret    -- Disqualified with Karet for eating (wrong-time intent `chuts lizmano`, Zevachim 29b)
  deriving DecidableEq, Repr, Inhabited

structure KorbanCase where
  korbanClass : KorbanClass
  location : SlaughterLocation
  hasBlemish : Bool
  wrongTimeIntentChutsLizmano : Bool  -- Pigul (Zevachim 29b)
  wrongPlaceIntentChutsLimkomo : Bool -- Pasul, not Pigul
  deriving DecidableEq, Repr, Inhabited

def evaluateKorban (c : KorbanCase) : KorbanVerdict :=
  let locOk :=
    match c.korbanClass, c.location with
    | .kodsheiKodashim, .northOfAltar => true
    | .kodashimKalim, .northOfAltar | .kodashimKalim, .otherCourtyard => true
    | _, _ => false
  if !locOk || c.hasBlemish then
    .invalidPasul
  else if c.wrongPlaceIntentChutsLimkomo then
    .invalidPasul
  else if c.wrongTimeIntentChutsLizmano then
    .pigulKaret
  else
    .valid

/-- Exact Tumah severity levels (Pesachim 14a, Sotah 29a, Mishnah Tahorot 2:2–7). -/
inductive TumahLevel where
  | aviAvot   -- Human corpse (`met`)
  | av        -- Sheretz, nevelah, zav, niddah, metzora, person/vessel touching corpse
  | rishon    -- First-degree derived impurity
  | sheni     -- Second-degree derived impurity
  | shlishi   -- Third-degree (disqualifies Terumah, renders Kodesh `revii`)
  | revii     -- Fourth-degree (disqualifies Kodesh only)
  | tahor     -- Ritually pure
  deriving DecidableEq, Repr, Inhabited

inductive PurityTarget where
  | personOrVessel
  | chullinFood   -- Ordinary non-sacred food (max affected level: Sheni)
  | terumahFood   -- Priestly gift (max affected level: Shlishi)
  | kodeshFood    -- Sacrificial food (max affected level: Revii)
  deriving DecidableEq, Repr, Inhabited

/-- Resulting Tumah level when `target` touches an impurity `src` (Pesachim 14a, Sotah 29a).
- Persons and vessels can only become impure from `aviAvot` (becoming `av`) or `av` (becoming `rishon`), never from `rishon`+.
- Chullin steps down 1 grade up to `sheni` (touching `sheni` leaves Chullin `tahor`).
- Terumah steps down 1 grade up to `shlishi` (touching `shlishi` leaves Terumah `tahor`).
- Kodesh steps down 1 grade up to `revii` (touching `revii` leaves Kodesh `tahor`). -/
def transmitTumah (src : TumahLevel) (target : PurityTarget) : TumahLevel :=
  match target with
  | .personOrVessel =>
    match src with
    | .aviAvot => .av
    | .av => .rishon
    | _ => .tahor
  | .chullinFood =>
    match src with
    | .aviAvot => .av
    | .av => .rishon
    | .rishon => .sheni
    | _ => .tahor
  | .terumahFood =>
    match src with
    | .aviAvot => .av
    | .av => .rishon
    | .rishon => .sheni
    | .sheni => .shlishi
    | _ => .tahor
  | .kodeshFood =>
    match src with
    | .aviAvot => .av
    | .av => .rishon
    | .rishon => .sheni
    | .sheni => .shlishi
    | .shlishi => .revii
    | _ => .tahor

end Talmud.Semantics.TempleAndPurity
