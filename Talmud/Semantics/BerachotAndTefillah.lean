import Talmud.Kernel.Basic

/-!
# Semantic Kernel 9: Blessings, Prayer, Shema, Minyan, and Daily Ritual (Berakhot & Menachot)

A closed, decidable model of food/drink blessings (`Birchot HaNehenin`, Berakhot 35a–44b),
after-blessings (`Birkat HaMazon`, `Me'ein Shalosh`, `Borei Nefashot`), Shema/Amidah/Birkat HaMazon
obligation levels, and Minyan quorum rules (`Davar shebikdushah`, Megillah 23b, Berakhot 21b).
-/

namespace Talmud.Semantics.BerachotAndTefillah

/-- Categories of food and drink for Birchot HaNehenin (Berakhot ch. 6, 35a–44b). -/
inductive FoodBlessingCategory where
  | fiveGrainsBread       -- Bread from wheat, barley, spelt, oats, rye
  | fiveGrainsMezonot     -- Cooked/baked five-grain products other than bread
  | grapeWine             -- Wine or grape juice
  | sevenSpeciesTreeFruit -- Grapes, figs, pomegranates, olives, dates
  | otherTreeFruit        -- Apples, oranges, etc.
  | groundProduce         -- Vegetables, legumes, bananas
  | waterForThirst        -- Water drunk to quench thirst (Berakhot 44a)
  | waterNotForThirst     -- Water drunk merely to swallow food/medicine, not for thirst (Berakhot 44a)
  | meatFishDairyOther    -- Meat, fish, eggs, milk, honey, other drinks
  deriving DecidableEq, Repr, Inhabited

/-- First blessing (`Beracha Rishonah`). -/
inductive FirstBeracha where
  | hamotzi
  | mezonot
  | hagefen
  | haetz
  | haadamah
  | shehakol
  | none
  deriving DecidableEq, Repr, Inhabited

/-- After-blessing (`Beracha Acharonah`). -/
inductive AfterBeracha where
  | birkatHamazon
  | alHamichyah
  | alHagefen
  | alHaetz
  | boreiNefashot
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Determine the required first blessing (`Beracha Rishonah`, Berakhot 35a–44a). -/
def firstBlessingOf (c : FoodBlessingCategory) : FirstBeracha :=
  match c with
  | .fiveGrainsBread => .hamotzi
  | .fiveGrainsMezonot => .mezonot
  | .grapeWine => .hagefen
  | .sevenSpeciesTreeFruit | .otherTreeFruit => .haetz
  | .groundProduce => .haadamah
  | .waterForThirst | .meatFishDairyOther => .shehakol
  | .waterNotForThirst => .none

/-- Determine the required after-blessing (`Beracha Acharonah`) given whether minimum volume (`shiur`) was consumed. -/
def afterBlessingOf (c : FoodBlessingCategory) (metShiur : Bool) : AfterBeracha :=
  if !metShiur then
    .none
  else
    match c with
    | .fiveGrainsBread => .birkatHamazon
    | .fiveGrainsMezonot => .alHamichyah
    | .grapeWine => .alHagefen
    | .sevenSpeciesTreeFruit => .alHaetz
    | .otherTreeFruit | .groundProduce | .waterForThirst | .meatFishDairyOther => .boreiNefashot
    | .waterNotForThirst => .none

/-- Priority order (`Seder Kadimah`) when two foods of different blessings are before a person (Berakhot 41a):
lower rank has higher priority (Bread -> Seven Species / Wine -> Mezonot -> Tree -> Ground -> Shehakol). -/
def berachaPriority : FirstBeracha → Nat
  | .hamotzi => 1
  | .hagefen => 2
  | .mezonot => 3
  | .haetz => 4
  | .haadamah => 5
  | .shehakol => 6
  | .none => 99

/-- Whether blessing `b1` precedes `b2` in `Seder Kadimah` (Berakhot 41a). -/
def precedesInPriority (b1 b2 : FirstBeracha) : Bool :=
  berachaPriority b1 < berachaPriority b2

/-- Daily ritual items and their obligation levels (Berakhot 20a–b, 26b, Menachot 43a). -/
inductive DailyRitual where
  | shema
  | amidah
  | birkatHamazon
  | tefillin
  | tzitzit
  | mezuzah
  deriving DecidableEq, Repr, Inhabited

inductive ObligationGrade where
  | torah
  | rabbinic
  | exempt
  deriving DecidableEq, Repr, Inhabited

/-- Obligation level of daily rituals (Berakhot 20b: women exempt from Shema and Tefillin as time-bound,
obligated in Tefillah/Amidah and Mezuzah; Birkat HaMazon is Torah when satiated, rabbinic on kezayit). -/
def dailyRitualObligation
    (r : DailyRitual)
    (isWoman : Bool)
    (isSatiated : Bool)
    (hasFourCornerGarment : Bool)
    (ownsDwelling : Bool) : ObligationGrade :=
  match r with
  | .shema => if isWoman then .exempt else .torah
  | .amidah => .rabbinic
  | .birkatHamazon => if isSatiated then .torah else .rabbinic
  | .tefillin => if isWoman then .exempt else .torah
  | .tzitzit => if isWoman || !hasFourCornerGarment then .exempt else .torah
  | .mezuzah => if ownsDwelling then .torah else .exempt

/-- Liturgical acts and quorum (`minyan`) requirements (Megillah 23b, Berakhot 21b). -/
inductive LiturgicalAct where
  | kaddish
  | barchu
  | kedushah
  | torahReading
  | priestlyBlessing
  | privateShema
  | privateAmidah
  deriving DecidableEq, Repr, Inhabited

def requiresMinyan (a : LiturgicalAct) : Bool :=
  match a with
  | .kaddish | .barchu | .kedushah | .torahReading | .priestlyBlessing => true
  | .privateShema | .privateAmidah => false

def liturgicalActPermitted (a : LiturgicalAct) (adultQuorumCount : Nat) : Bool :=
  if requiresMinyan a then adultQuorumCount >= 10 else true

/-- Post-facto (`Bedi'avad`) validity of an alternate first blessing (Berachot 40a–40b, SA OC 206:1–2):
- `shehakol` covers all foods/drinks bedi'avad.
- `haadamah` covers `haetz` (tree fruit) bedi'avad.
- `hamotzi` covers `mezonot` (grain pastries) bedi'avad. -/
def blessingCoversBediavad (recited : FirstBeracha) (required : FirstBeracha) : Bool :=
  if recited == required then
    true
  else
    match recited, required with
    | .shehakol, .none => false
    | .shehakol, _ => true
    | .haadamah, .haetz => true
    | .hamotzi, .mezonot => true
    | _, _ => false

/-- Primary vs. secondary food (`Ikar v'Tafel`, Berachot 44a, SA OC 212):
A secondary food eaten solely to accompany a primary food does not receive a separate blessing unless it is one of the 5 grain species (`mezonot`) present for taste. -/
def requiresSeparateTafelBlessing (isFiveGrainForTaste : Bool) (eatenAloneNotWithIkar : Bool) : Bool :=
  isFiveGrainForTaste || eatenAloneNotWithIkar

/-- Ritual handwashing for bread (`Netilat Yadayim`, Chullin 105a–107b, SA OC 158–161). -/
structure NetilatYadayimCase where
  waterAtLeastReviit : Bool
  pouredFromWholeVessel : Bool
  pouredByHumanForce : Bool
  handsFreeOfChatzitzah : Bool
  waterNotDiscoloredOrUsed : Bool
  deriving DecidableEq, Repr, Inhabited

def netilatYadayimValid (n : NetilatYadayimCase) : Bool :=
  n.waterAtLeastReviit &&
  n.pouredFromWholeVessel &&
  n.pouredByHumanForce &&
  n.handsFreeOfChatzitzah &&
  n.waterNotDiscoloredOrUsed

/-- Whether reciting the blessing `Al Netilat Yadayim` is required for bread (SA OC 158:2–3):
Washing required even for less than a `kabeitzah`, but the blessing requires eating at least a `kabeitzah` (~54g). -/
def netilatYadayimBlessingRequired (breadAtLeastKabeitzah : Bool) : Bool :=
  breadAtLeastKabeitzah

/-- Mezuzah obligation for a room (Yoma 11b, Menachot 33a, SA YD 286). -/
structure MezuzahRoomCase where
  areaAtLeast16SqAmot : Bool     -- Equivalent to 4x4 amot
  hasTwoDoorpostsAndLintel : Bool
  hasCeiling : Bool
  permanentHumanDwelling : Bool
  isBathroomOrBathhouse : Bool
  deriving DecidableEq, Repr, Inhabited

def mezuzahRequired (r : MezuzahRoomCase) : Bool :=
  r.areaAtLeast16SqAmot &&
  r.hasTwoDoorpostsAndLintel &&
  r.hasCeiling &&
  r.permanentHumanDwelling &&
  (!r.isBathroomOrBathhouse)

/-- Tzitzit obligation on a garment (Menachot 40a–43b, SA OC 8–19). -/
def tzitzitRequired (corners : Nat) (wornByDay : Bool) (isAdultGarmentSize : Bool) : Bool :=
  corners >= 4 && wornByDay && isAdultGarmentSize

/-- Tefillin obligation (Menachot 36b, SA OC 31, 38): adult male on weekdays during daytime (not Shabbat or Yom Tov). -/
def tefillinRequired (isAdultMale : Bool) (isShabbatOrYomTov : Bool) (isDaytime : Bool) : Bool :=
  isAdultMale && (!isShabbatOrYomTov) && isDaytime

/-- Zimun quorum for Birkat HaMazon (Berakhot 45a, 49b, SA OC 192–200). -/
inductive ZimunLevel where
  | noZimun
  | standardZimun      -- 3 to 9 adult men (or voluntary 3 women)
  | zimunWithGodsName  -- 10+ adult men (`Elokeinu`)
  deriving DecidableEq, Repr, Inhabited

def evaluateZimun (adultMenEatingBread : Nat) (adultWomenOnlyEatingBread : Nat) : ZimunLevel :=
  if adultMenEatingBread >= 10 then
    .zimunWithGodsName
  else if adultMenEatingBread >= 3 then
    .standardZimun
  else if adultMenEatingBread == 0 && adultWomenOnlyEatingBread >= 3 then
    .standardZimun
  else
    .noZimun

/-- Number of Torah reading Aliyot by occasion (Megillah 21a, SA OC 135, 282, 423, 619). -/
inductive TorahReadingOccasion where
  | weekdayMonThuOrShabbatMincha
  | roshChodeshOrCholHaMoed
  | yomTov
  | yomKippur
  | shabbatMorning
  deriving DecidableEq, Repr, Inhabited

def requiredAliyotCount : TorahReadingOccasion → Nat
  | .weekdayMonThuOrShabbatMincha => 3
  | .roshChodeshOrCholHaMoed => 4
  | .yomTov => 5
  | .yomKippur => 6
  | .shabbatMorning => 7

/-- Whether omitting an Amidah seasonal/festival insertion requires repeating the Amidah (Berakhot 30b, Ta'anit 3b, SA OC 114, 117, 422, 682). -/
inductive AmidahOmissionCase where
  | yaalehVeYavoRoshChodeshMaariv    -- Does NOT repeat (no Kiddush HaChodesh at night, Berakhot 30b)
  | yaalehVeYavoRoshChodeshShacharit -- MUST repeat
  | yaalehVeYavoCholHaMoed           -- MUST repeat
  | alHaNissimChanukahOrPurim        -- Does NOT repeat
  | mashivHaRuachInWinterAfterMoridHaTal -- Sephardi does not repeat (said Morid HaTal); Ashkenazi repeats if omitted both
  | vtenTalUMatarInWinter            -- MUST repeat
  | mashivHaRuachSaidMistakenlyInSummer -- MUST repeat (Ta'anit 3b)
  deriving DecidableEq, Repr, Inhabited

def omissionRequiresRepeatingAmidah (c : AmidahOmissionCase) : Bool :=
  match c with
  | .yaalehVeYavoRoshChodeshMaariv => false
  | .alHaNissimChanukahOrPurim => false
  | .mashivHaRuachInWinterAfterMoridHaTal => false
  | .yaalehVeYavoRoshChodeshShacharit => true
  | .yaalehVeYavoCholHaMoed => true
  | .vtenTalUMatarInWinter => true
  | .mashivHaRuachSaidMistakenlyInSummer => true

/-- Traveler's prayer (`Tefillat HaDerech`, Berakhot 29b, SA OC 110:7):
Recited with God's name ONLY when traveling outside city limits for at least 1 `parsah` (~4.6 km / 72 min). -/
def tefillatHaDerechWithShemRequired (outsideCityLimits : Bool) (distanceAtLeastOneParsah : Bool) : Bool :=
  outsideCityLimits && distanceAtLeastOneParsah

/-- Thanksgiving blessing (`Birkat HaGomel`, Berakhot 54b, SA OC 219):
Applies to the 4 classic deliveries: sea voyage, desert/intercity flight, recovery from serious illness, release from captivity. -/
inductive HagomelEvent where
  | seaVoyage
  | desertOrIntercityFlight
  | seriousIllnessRecovery
  | releaseFromPrison
  | ordinaryDailyCommute
  deriving DecidableEq, Repr, Inhabited

def birkatHaGomelRequired (e : HagomelEvent) (minyanPresent : Bool) : Bool :=
  match e with
  | .ordinaryDailyCommute => false
  | _ => minyanPresent

/-- Shehecheyanu blessing criteria (Berakhot 54a, Eruvin 40b, SA OC 223–225). -/
inductive ShehecheyanuOccasion where
  | newSeasonalFruit
  | newImportantGarment
  | majorFestivalOrHolidayMitzvah
  | stapleFruitAvailableYearRound
  deriving DecidableEq, Repr, Inhabited

def shehecheyanuRequired : ShehecheyanuOccasion → Bool
  | .newSeasonalFruit | .newImportantGarment | .majorFestivalOrHolidayMitzvah => true
  | .stapleFruitAvailableYearRound => false

end Talmud.Semantics.BerachotAndTefillah
