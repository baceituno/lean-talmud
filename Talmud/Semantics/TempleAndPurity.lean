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

/-- Dough tithe (`Challah`, Numbers 15:20, Challah 1:1–2:6, Pesachim 48a, SA YD 324):
Applies to the 5 grain species (wheat, barley, spelt, oats, rye) owned by a Jew.
Minimum ~1,200g flour requires separation without blessing; >= ~1,666g flour requires separation with blessing. -/
inductive ChallahVerdict where
  | exempt
  | separateWithoutBlessing
  | separateWithBlessing
  deriving DecidableEq, Repr, Inhabited

def evaluateChallah (isFiveGrainSpecies : Bool) (ownedByJew : Bool) (flourGrams : Nat) : ChallahVerdict :=
  if !isFiveGrainSpecies || !ownedByJew || flourGrams < 1200 then
    .exempt
  else if flourGrams < 1666 then
    .separateWithoutBlessing
  else
    .separateWithBlessing

/-- Sabbatical agricultural year (`Shemittah`, Leviticus 25, Shevi'it 1–9, Rosh Hashanah 9a):
Applies in the Land of Israel in the 7th year; plowing/planting/pruning/harvesting prohibited, while preventive maintenance (`okmei ilana`) and `Otzar Beit Din` distribution are permitted. -/
inductive ShemittahAct where
  | plowingOrPlanting
  | commercialHarvesting
  | preventiveTreePreservation
  | otzarBeitDinDistribution
  deriving DecidableEq, Repr, Inhabited

def shemittahActPermitted (inLandOfIsrael : Bool) (isSeventhYear : Bool) (act : ShemittahAct) : Bool :=
  if !inLandOfIsrael || !isSeventhYear then
    true
  else
    match act with
    | .plowingOrPlanting | .commercialHarvesting => false
    | .preventiveTreePreservation | .otzarBeitDinDistribution => true

/-- Vow and oath annulment (`Hatarat Nedarim`, Nedarim 21b, 78a, SA YD 228):
Requires either 1 expert sage (`yachid mumcheh`) OR 3 knowledgeable laymen, PLUS valid grounds (`petach` or genuine regret `charatah`). -/
def vowAnnulmentValid (hasExpertSage : Bool) (laymenPanelCount : Nat) (hasPetachOrCharatah : Bool) : Bool :=
  hasPetachOrCharatah && (hasExpertSage || laymenPanelCount >= 3)

/-- Corpse impurity purification (`Parah Adumah`, Numbers 19, Nazir 54b):
Requires sprinkling with Red Heifer ashes on Day 3 and Day 7, mikveh immersion, and nightfall. -/
def corpseImpurityPurified (sprinkledDay3 : Bool) (sprinkledDay7 : Bool) (immersedInMikveh : Bool) (nightfallPassed : Bool) : Bool :=
  sprinkledDay3 && sprinkledDay7 && immersedInMikveh && nightfallPassed

/-- Agricultural forbidden mixtures (`Kilayim`, Leviticus 19:19, Kiddushin 39a, SA YD 295–297). -/
inductive KilayimType where
  | kilEiZeraimSeeds     -- Prohibited in Land of Israel
  | kilEiHaKeremVineyard -- Prohibited in Israel (Torah) & Diaspora (Rabbinic)
  | kilEiBehemahAnimals  -- Crossbreeding prohibited everywhere (Torah)
  deriving DecidableEq, Repr, Inhabited

def kilayimPermitted (k : KilayimType) (inLandOfIsrael : Bool) : Bool :=
  match k with
  | .kilEiZeraimSeeds => !inLandOfIsrael
  | .kilEiHaKeremVineyard => false
  | .kilEiBehemahAnimals => false

/-- First fruits (`Bikkurim`, Deuteronomy 26, Mishnah Bikkurim 1:3):
Brought to the Temple ONLY from the Seven Species of the Land of Israel (wheat, barley, grapes, figs, pomegranates, olives, dates). -/
inductive CropSpecies where
  | wheat | barley | grapes | figs | pomegranates | olives | dates
  | applesOrOtherFruit
  | vegetables
  deriving DecidableEq, Repr, Inhabited

def isBikkurimSpecies : CropSpecies → Bool
  | .wheat | .barley | .grapes | .figs | .pomegranates | .olives | .dates => true
  | .applesOrOtherFruit | .vegetables => false

/-- Nazirite vow (`Nazir`, Numbers 6, Nazir 5a, 34b):
Unspecified duration (`stam nezirut`) is 30 days; three prohibitions: grape products, cutting hair, and corpse impurity. -/
def standardNazirDays (specifiedDays : Nat) : Nat :=
  if specifiedDays < 30 then 30 else specifiedDays

inductive NazirAct where
  | consumingGrapeOrWine
  | cuttingHair
  | corpseImpurityContact
  | drinkingBeerOrAppleCider
  deriving DecidableEq, Repr, Inhabited

def nazirActPermitted : NazirAct → Bool
  | .consumingGrapeOrWine | .cuttingHair | .corpseImpurityContact => false
  | .drinkingBeerOrAppleCider => true

/-- Oath conflicting with a Torah commandment (`Mushba v'Omed meHar Sinai`, Shevuot 27a, SA YD 236):
An oath to fulfill or violate an existing Torah commandment does NOT take effect as a binding Torah `shevuat bitui`. -/
def oathTakesEffectAsShevuatBitui (conflictsWithOrDuplicatesTorahMitzvah : Bool) : Bool :=
  !conflictsWithOrDuplicatesTorahMitzvah

/-- Misuse of consecrated Temple property (`Me'ilah`, Leviticus 5:15, Me'ilah 18a):
Unintentional personal benefit >= 1 perutah from `hekdesh` obligates principal + 1/5 (`chomesh`) + `Asham Me'ilot`. -/
def meilahObligated (benefitInPerutot : Nat) (wasUnintentional : Bool) (itemIsConsecratedHekdesh : Bool) : Bool :=
  itemIsConsecratedHekdesh && wasUnintentional && benefitInPerutot >= 1

end Talmud.Semantics.TempleAndPurity
