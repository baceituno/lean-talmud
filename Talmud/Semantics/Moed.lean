import Talmud.Kernel.Basic

/-!
# Semantic Kernel 10: Festivals, Yom Tov, Pesach, Sukkot, Yom Kippur, Chanukah, and Purim (Seder Moed)

A closed, decidable model of Yom Tov `ochel nefesh` and `mitoch` (Beitzah 12a, Megillah 7b),
Pesach chametz and kitniyot (Pesachim 35a), Sukkah structural validity (Sukkah 2a–11b),
Yom Kippur afflictions vs. `pikuach nefesh` (Yoma 73b, 82a), and Chanukah/Purim rules.
-/

namespace Talmud.Semantics.Moed

/-- Jewish festivals and fast days (Seder Moed). -/
inductive Festival where
  | pesach
  | shavuot
  | roshHashanah
  | yomKippur
  | sukkot
  | sheminiAtzeret
  | chanukah
  | purim
  | tishaBav
  deriving DecidableEq, Repr, Inhabited

/-- Whether melacha (non-food-prep creative work) is biblically prohibited on this day. -/
def isBiblicalYomTovOrFast (f : Festival) : Bool :=
  match f with
  | .pesach | .shavuot | .roshHashanah | .yomKippur | .sukkot | .sheminiAtzeret => true
  | .chanukah | .purim | .tishaBav => false

/-- Creative actions evaluated on Yom Tov (Beitzah 12a, 23b, 33a). -/
inductive YomTovAct where
  | foodPrepOchelNefesh      -- Cooking/baking/slaughtering directly for Yom Tov food
  | carryingNotForFood       -- Carrying a Sefer Torah or child (permitted via `mitoch` by Beit Hillel)
  | transferExistingFire     -- Lighting from a pre-existing flame
  | createNewFire            -- Striking a brand new fire (`molid`, Beitzah 33a)
  | buildingOrWriting        -- Non-food melacha (boneh, kotev, etc.)
  deriving DecidableEq, Repr, Inhabited

inductive YomTovShitta where
  | beitHillel  -- Accepts `mitoch` (Beitzah 12a): carrying/transferring fire permitted even for non-food Yom Tov need
  | beitShammai -- Rejects `mitoch`: strictly limited to direct `ochel nefesh`
  deriving DecidableEq, Repr, Inhabited

/-- Whether `act` is permitted on `f` under `shitta` (Megillah 7b: only difference between Shabbat and Yom Tov is `ochel nefesh`). -/
def yomTovActPermitted (s : YomTovShitta) (f : Festival) (act : YomTovAct) : Bool :=
  match f with
  | .chanukah | .purim | .tishaBav => true
  | .yomKippur => false  -- Yom Kippur equals Shabbat for all melachot (no `ochel nefesh`!)
  | .pesach | .shavuot | .roshHashanah | .sukkot | .sheminiAtzeret =>
    match act with
    | .foodPrepOchelNefesh => true
    | .transferExistingFire => true
    | .carryingNotForFood =>
      match s with
      | .beitHillel => true
      | .beitShammai => false
    | .createNewFire => false
    | .buildingOrWriting => false

/-- Grain and plant categories for Pesach chametz law (Pesachim 35a). -/
inductive PesachGrain where
  | wheat | barley | spelt | oats | rye  -- The 5 chametz grains
  | riceOrLegumesKitniyot                -- Kitniyot (Ashkenazic custom)
  | fruitOrVegetable                     -- Always kosher for Pesach
  deriving DecidableEq, Repr, Inhabited

inductive PesachCustom where
  | sephardic   -- Permits kitniyot
  | ashkenazic  -- Prohibits kitniyot by custom
  deriving DecidableEq, Repr, Inhabited

def isFiveGrain : PesachGrain → Bool
  | .wheat | .barley | .spelt | .oats | .rye => true
  | _ => false

/-- Whether an item is permitted to eat on Pesach (`leavened` = fermented with water >= 18 minutes). -/
def permittedOnPesach (c : PesachCustom) (g : PesachGrain) (leavened : Bool) : Bool :=
  if isFiveGrain g then
    !leavened
  else
    match g with
    | .riceOrLegumesKitniyot =>
      match c with
      | .sephardic => true
      | .ashkenazic => false
    | _ => true

/-- Structural specification of a Sukkah (Mishnah Sukkah 1:1, 2a–11b).
Height is measured in tefachim (1 amah = 6 tefachim, so 20 amot = 120 tefachim). -/
structure SukkahSpec where
  heightTefachim : Nat
  wallCount : Nat
  moreShadeThanSun : Bool
  schachFromGround : Bool
  schachDetached : Bool
  schachSusceptibleToTumah : Bool
  underRoofOrTree : Bool
  deriving DecidableEq, Repr, Inhabited

inductive SukkahShitta where
  | chachamim  -- Max height 20 amot (120 tefachim), min height 10 tefachim
  | rYehudah   -- Permits height above 20 amot (Sukkah 2a)
  deriving DecidableEq, Repr, Inhabited

def sukkahValid (s : SukkahShitta) (sk : SukkahSpec) : Bool :=
  let heightOk :=
    sk.heightTefachim >= 10 &&
    match s with
    | .chachamim => sk.heightTefachim <= 120
    | .rYehudah => true
  heightOk &&
  sk.wallCount >= 3 &&
  sk.moreShadeThanSun &&
  sk.schachFromGround &&
  sk.schachDetached &&
  !sk.schachSusceptibleToTumah &&
  !sk.underRoofOrTree

/-- The five afflictions of Yom Kippur (Mishnah Yoma 8:1, 73b, 82a). -/
inductive YomKippurAffliction where
  | eatingOrDrinking
  | washingForPleasure
  | anointing
  | leatherShoes
  | maritalRelations
  deriving DecidableEq, Repr, Inhabited

def yomKippurAfflictionPermitted (_aff : YomKippurAffliction) (pikuachNefesh : Bool) : Bool :=
  if pikuachNefesh then true else false

/-- Chanukah candle lighting progression (Shabbat 21b: Beit Hillel increases 1..8, Beit Shammai decreases 8..1). -/
def chanukahLights (s : YomTovShitta) (night : Nat) : Nat :=
  if night < 1 || night > 8 then 0
  else
    match s with
    | .beitHillel => night
    | .beitShammai => 9 - night

/-- Four Species (`Arba Minim`) validity on Sukkot (Sukkah 29b–41b, SA OC 645–658).
Ownership (`lachem`) is required on Day 1; borrowed species are valid on Days 2–7. -/
structure ArbaMinimCase where
  hasOneLulav : Bool
  hasOneEtrog : Bool
  hadassimCount : Nat          -- Minimum 3
  aravotCount : Nat            -- Minimum 2
  ownedByUser : Bool           -- Required on Day 1 (`lachem`)
  isFirstDay : Bool
  freeOfDisqualifyingBlemish : Bool
  deriving DecidableEq, Repr, Inhabited

def arbaMinimValid (a : ArbaMinimCase) : Bool :=
  a.hasOneLulav &&
  a.hasOneEtrog &&
  a.hadassimCount >= 3 &&
  a.aravotCount >= 2 &&
  a.freeOfDisqualifyingBlemish &&
  ((!a.isFirstDay) || a.ownedByUser)

/-- Shofar validity on Rosh Hashanah (Rosh Hashanah 26a–29b, SA OC 586–588). -/
def shofarPermittedAndValid
    (isKosherAnimalHorn : Bool)
    (isCowOrOxHorn : Bool)
    (isFreeOfDisqualifyingCrack : Bool)
    (isShabbatOutsideTemple : Bool) : Bool :=
  isKosherAnimalHorn && (!isCowOrOxHorn) && isFreeOfDisqualifyingCrack && (!isShabbatOutsideTemple)

/-- Megillat Esther reading day (Megillah 2a, SA OC 688): 15th Adar for cities walled since Joshua (Shushan Purim), 14th Adar elsewhere. -/
def megillahReadingAdarDay (walledSinceJoshua : Bool) : Nat :=
  if walledSinceJoshua then 15 else 14

/-- Chol HaMoed permitted work criteria (Moed Katan 2a–13b, SA OC 530–544). -/
inductive CholHaMoedReason where
  | davarHaAved       -- Preventing irreparable financial loss
  | tzorechHaMoed     -- Festival food or physical need
  | tzorcheiRabbim    -- Public communal need
  | poelEinLoMaYochal -- Impoverished worker needing food for the festival
  | ordinaryCommerce
  deriving DecidableEq, Repr, Inhabited

def cholHaMoedWorkPermitted (reason : CholHaMoedReason) (deliberatelyDelayedToMoed : Bool) : Bool :=
  match reason with
  | .ordinaryCommerce => false
  | .davarHaAved => !deliberatelyDelayedToMoed
  | .tzorechHaMoed | .tzorcheiRabbim | .poelEinLoMaYochal => true

/-- Fast day obligations (Pesachim 54b, Ta'anit 30a, SA OC 550, 554, 618). -/
inductive FastDayType where
  | yomKippur
  | tishaBAv
  | minorFast  -- Tzom Gedaliah, 10 Tevet, Ta'anit Esther, 17 Tammuz
  deriving DecidableEq, Repr, Inhabited

def mustFast (fast : FastDayType) (pikuachNefesh : Bool) (isPregnantOrNursing : Bool) (isNonLifeThreateningIll : Bool) : Bool :=
  if pikuachNefesh then
    false
  else
    match fast with
    | .yomKippur => true
    | .tishaBAv => !isNonLifeThreateningIll
    | .minorFast => (!isPregnantOrNursing) && (!isNonLifeThreateningIll)

/-- Sefirat HaOmer continuous counting rule (Menachot 65b, SA OC 489:8):
Missing a complete day (night + following day) forfeits the blessing on remaining nights, though counting continues without a blessing. -/
def canContinueOmerWithBlessing (missedFullDay : Bool) : Bool :=
  !missedFullDay

end Talmud.Semantics.Moed
