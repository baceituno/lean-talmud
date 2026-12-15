import Talmud.Kernel.Basic

/-!
# Semantic Kernel 8: Kashrut, Dietary Taxonomy, Meat-Milk, and Mixtures (Chullin)

A closed, decidable model of kosher vs. non-kosher substances (inanimate natural substances like
water and salt, plants, land mammals' split hooves and cud, fish fins and scales, birds, insects),
`shechita` and `treifah`, meat-and-milk separation (Chullin 104b–115b), and nullification in
mixtures (`bitul b'shishim`, `min bemino`, `beriah`, `davar sheyesh lo matirin`, Chullin 97a–100a).
-/

namespace Talmud.Semantics.Kashrut

/-- Fundamental dietary category of a food or drink item. -/
inductive FoodKind where
  | inanimateNatural   -- Water, salt, minerals (no species prohibition, inherently pareve)
  | plantUninfested    -- Fruits, vegetables, grains free of insects
  | landMammal         -- Behemah / Chayah (Leviticus 11:3)
  | fish               -- Aquatic species (Leviticus 11:9)
  | bird               -- Fowl (Leviticus 11:13–19, Chullin 59a)
  | insect             -- Sheretz ha'aretz / ha'of (except kosher locusts)
  | kosherLocust       -- Four permitted locust species with tradition (Chullin 59a)
  | milkOfAnimal       -- Milk derived from a land mammal (Bechorot 5b: `hayotzei min hatamei tamei`)
  | eggOfBird          -- Egg derived from a bird
  deriving DecidableEq, Repr, Inhabited

/-- Biblical kosher signs for land mammals (Leviticus 11:3, Chullin 59a). -/
structure MammalSigns where
  splitHooves : Bool
  chewsCud : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Biblical kosher signs for fish (Leviticus 11:9, Niddah 51b, Chullin 66b). -/
structure FishSigns where
  hasFins : Bool
  hasScales : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Complete halakhic description of an item for dietary evaluation. -/
structure FoodItem where
  kind : FoodKind
  mammalSigns : MammalSigns
  fishSigns : FishSigns
  kosherBirdTradition : Bool
  validShechita : Bool
  isTreifah : Bool        -- Fatal organic defect (Chullin ch. 3)
  bloodRemoved : Bool     -- Salting/broiling for meat/poultry
  deriving DecidableEq, Repr, Inhabited

/-- Halakhic dietary status of a standalone food or drink item. -/
inductive DietaryStatus where
  | kosherPareve
  | kosherMeat
  | kosherDairy
  | notKosherTorah
  | notKosherRabbinic
  deriving DecidableEq, Repr, Inhabited

/-- Canonical water item: inanimate natural substance, inherently kosher and pareve. -/
def plainWater : FoodItem :=
  ⟨.inanimateNatural, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩

/-- Canonical salt item: inanimate natural substance, inherently kosher and pareve. -/
def plainSalt : FoodItem :=
  ⟨.inanimateNatural, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩

/-- Whether a land mammal species is kosher (requires BOTH split hooves and chewing cud). -/
def mammalSpeciesKosher (s : MammalSigns) : Bool :=
  s.splitHooves && s.chewsCud

/-- Whether a fish species is kosher (requires fins and scales; Mishnah Niddah 51b notes scales imply fins). -/
def fishSpeciesKosher (s : FishSigns) : Bool :=
  s.hasFins && s.hasScales

/-- Evaluate the standalone kosher status of any `FoodItem` (Chullin, Bechorot 5b).
- Inanimate natural substances (water, salt) and uninfested plants are `kosherPareve` (no shechita needed).
- Fish requires fins + scales, no shechita, and is `kosherPareve`.
- Land mammals require split hooves + cud + valid shechita + not treifah + blood removed -> `kosherMeat`.
- Birds require kosher bird tradition + valid shechita + not treifah + blood removed -> `kosherMeat`.
- Milk follows the species of its source mammal (`hayotzei min hatamei tamei`, Bechorot 5b) -> `kosherDairy` iff kosher mammal.
- Eggs follow the species of the source bird -> `kosherPareve` iff kosher bird. -/
def evaluateFoodKosher (f : FoodItem) : DietaryStatus :=
  match f.kind with
  | .inanimateNatural => .kosherPareve
  | .plantUninfested => .kosherPareve
  | .kosherLocust => .kosherPareve
  | .insect => .notKosherTorah
  | .fish =>
    if fishSpeciesKosher f.fishSigns then .kosherPareve else .notKosherTorah
  | .landMammal =>
    if mammalSpeciesKosher f.mammalSigns && f.validShechita && !f.isTreifah && f.bloodRemoved then
      .kosherMeat
    else
      .notKosherTorah
  | .bird =>
    if f.kosherBirdTradition && f.validShechita && !f.isTreifah && f.bloodRemoved then
      .kosherMeat
    else
      .notKosherTorah
  | .milkOfAnimal =>
    if mammalSpeciesKosher f.mammalSigns && !f.isTreifah then .kosherDairy else .notKosherTorah
  | .eggOfBird =>
    if f.kosherBirdTradition && !f.isTreifah then .kosherPareve else .notKosherTorah

/-- Meat-and-milk (`basar bechalav`) dispute (Chullin 113a–115b). -/
inductive MeatSource where
  | domesticatedMammal  -- Behemah (cow, sheep, goat): Torah prohibition on cooking, eating, benefit
  | wildMammal          -- Chayah (deer): rabbinic prohibition on eating
  | poultry             -- Of (chicken): rabbinic per Chachamim, permitted per R. Yosi HaGelili
  | fish                -- Pareve: permitted with milk (no meat-milk prohibition)
  | pareve              -- Water, plants, eggs: permitted with both meat and milk
  deriving DecidableEq, Repr, Inhabited

inductive MeatMilkAction where
  | cooking
  | eating
  | derivingBenefit
  deriving DecidableEq, Repr, Inhabited

inductive MeatMilkShitta where
  | chachamim       -- Majority: domesticated mammal Torah (cook/eat/benefit); wild & poultry rabbinic on eating
  | rYosiHaGelili   -- Chullin 113a: permits poultry with milk completely
  deriving DecidableEq, Repr, Inhabited

inductive MeatMilkVerdict where
  | permitted
  | forbiddenRabbinic
  | forbiddenTorah
  deriving DecidableEq, Repr, Inhabited

def evaluateMeatMilk (s : MeatMilkShitta) (src : MeatSource) (act : MeatMilkAction) : MeatMilkVerdict :=
  match src with
  | .fish | .pareve => .permitted
  | .domesticatedMammal => .forbiddenTorah
  | .wildMammal =>
    match act with
    | .eating => .forbiddenRabbinic
    | .cooking | .derivingBenefit => .permitted
  | .poultry =>
    match s with
    | .rYosiHaGelili => .permitted
    | .chachamim =>
      match act with
      | .eating => .forbiddenRabbinic
      | .cooking | .derivingBenefit => .permitted

/-- Nullification in mixtures (`bitul b'shishim`, Chullin 97a–100a, Beitzah 3b). -/
inductive BitulShitta where
  | chachamim   -- Standard 60:1 (`shishim`) nullification for accidental mixtures
  | rYehudah    -- `Min bemino lo batel` (same-species mixture never nullifies)
  deriving DecidableEq, Repr, Inhabited

structure MixtureCase where
  permittedParts : Nat
  forbiddenParts : Nat
  sameSpecies : Bool              -- Min bemino
  isBeriah : Bool                 -- Whole intact forbidden creature (e.g. whole ant)
  davarSheyeshLoMatirin : Bool    -- Item that will become permitted without bitul (e.g. chametz after Pesach / egg laid on Yom Tov)
  intentional : Bool              -- `Ein mevatlin issur lechatchilah`
  forbiddenIsChametzOnPesach : Bool -- Chametz on Pesach forbids in `mashehu` (any amount)
  deriving DecidableEq, Repr, Inhabited

/-- Whether an accidental mixture is permitted by nullification (`bitul`). -/
def mixturePermitted (s : BitulShitta) (m : MixtureCase) : Bool :=
  if m.forbiddenParts == 0 then
    true
  else if m.intentional || m.isBeriah || m.davarSheyeshLoMatirin || m.forbiddenIsChametzOnPesach then
    false
  else
    match s with
    | .rYehudah =>
      if m.sameSpecies then false else m.permittedParts >= 60 * m.forbiddenParts
    | .chachamim =>
      m.permittedParts >= 60 * m.forbiddenParts

end Talmud.Semantics.Kashrut
