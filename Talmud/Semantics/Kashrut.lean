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

/-!
### Utensil Taste Absorption (`Bliah`), Heat Transfer (`Kli Rishon`/`Kli Sheni`), Kashering, Tevilah, and Waiting Periods
(Avodah Zarah 67b–76a, Chullin 97a–111b, Pesachim 30a)
-/

/-- Utensil material for absorption and kashering (`kebol'o kach polto`, Pesachim 30a, Avodah Zarah 75b–76a). -/
inductive VesselMaterial where
  | metal
  | wood
  | stone
  | earthenware   -- Cheres: absorbs permanently, cannot be kashered by hag'alah (Leviticus 6:21, Pesachim 30b)
  | glass         -- Subject to Sephardi (non-absorbing) vs. Ashkenazi (strict like earthenware) dispute
  deriving DecidableEq, Repr, Inhabited

/-- Halakhic tradition governing glass vessels and secondary pareve transfer (`nat bar nat`). -/
inductive KashrutTradition where
  | sephardiMechaber  -- Shulchan Aruch: glass does not absorb; `nat bar nat` permitted even lechatchilah (YD 95:1-2)
  | ashkenaziRema     -- Rema: glass strict like earthenware; `nat bar nat` permitted bedi'avad, avoided lechatchilah
  deriving DecidableEq, Repr, Inhabited

/-- Thermal level at which food contacts a vessel or another substance (Shabbat 40b, Pesachim 76a, Avodah Zarah 75b). -/
inductive HeatLevel where
  | cold            -- Below yad soledet bo (not soaking >= 24 hours, not sharp/salted)
  | kliShlishi      -- Third vessel (does not cook or transfer absorbed taste normally)
  | kliSheni        -- Second vessel off the fire (normally does not cook/transfer unless davar gush or davar charif)
  | iruyKliRishon   -- Pouring directly from a boiling kli rishon (cooks/transfers outer layer `kedei kelipah`)
  | kliRishon       -- Primary cooking pot (yad soledet bo: transfers absorbed taste)
  | directFire      -- Dry heat / roasting / broiling directly over fire (`al yedei ha'ur`)
  deriving DecidableEq, Repr, Inhabited

/-- Halakhic status of a utensil or food in a vessel-contact scenario. -/
inductive VesselStatus where
  | pareve
  | meat
  | dairy
  | nonKosher
  deriving DecidableEq, Repr, Inhabited

/-- Verdict for food cooked in or contacting a vessel of potentially conflicting status. -/
inductive UtensilContactVerdict where
  | permittedLechatchilah
  | permittedBediavad       -- Food permitted after the fact (e.g. aino ben yomo / noten ta'am lifgam, or Ashkenazi nat bar nat)
  | forbidden               -- Food forbidden (ben yomo active hot conflict without 60:1 bitul)
  deriving DecidableEq, Repr, Inhabited

/-- Full description of a utensil taste-transfer (`bliah` / `noten ta'am`) scenario. -/
structure UtensilTransferCase where
  tradition : KashrutTradition
  vesselMaterial : VesselMaterial
  vesselStatus : VesselStatus
  foodStatus : VesselStatus
  benYomo : Bool            -- Used hot with its status within the past 24 hours (Avodah Zarah 67b: `noten ta'am lifgam` after 24h)
  heat : HeatLevel
  isDavarCharif : Bool      -- Sharp food (onion, garlic, lemon, radish): `duchka desakina` transfers even cold/non-ben-yomo (Chullin 111b)
  isDavarGush : Bool        -- Hot solid mass retaining heat even in a kli sheni
  soaking24Hours : Bool     -- `Kavush kemevushal` (liquid soaking >= 24h acts like cooking, Pesachim 76a)
  ratioAtLeast60 : Bool     -- Volume of food >= 60x the absorbing/conflicting volume
  isSecondaryNatBarNat : Bool -- Pareve food cooked in a clean meat/dairy pot, then eaten with the opposite type (Chullin 111b)
  deriving DecidableEq, Repr, Inhabited

/-- Whether two `VesselStatus` values conflict (meat vs. dairy, or either/pareve vs. nonKosher). -/
def statusesConflict (a b : VesselStatus) : Bool :=
  match a, b with
  | .nonKosher, .nonKosher => false
  | .nonKosher, _ | _, .nonKosher => true
  | .meat, .dairy | .dairy, .meat => true
  | _, _ => false

/-- Whether taste actually transfers from the vessel under `UtensilTransferCase` (Avodah Zarah 67b–76a, Chullin 111b). -/
def tasteTransfersFromVessel (c : UtensilTransferCase) : Bool :=
  if c.vesselMaterial == .glass && c.tradition == .sephardiMechaber then
    false
  else if c.soaking24Hours || c.isDavarCharif then
    true
  else
    match c.heat with
    | .kliRishon | .iruyKliRishon | .directFire => true
    | .kliSheni => c.isDavarGush
    | .kliShlishi | .cold => false

/-- Evaluate the resulting food status in a utensil taste-transfer (`bliah`) case.
- Non-conflicting clean vessel/food without secondary `nat bar nat`: `permittedLechatchilah`.
- Secondary pareve transfer (`nat bar nat`, e.g. pareve water/vegetables cooked in a clean meat pot then mixed with dairy):
  - Sephardi/Mechaber: `permittedLechatchilah` (unless sharp food `davar charif` makes it meaty).
  - Ashkenazi/Rema: `permittedBediavad` (avoided lechatchilah; if sharp food `davar charif` in a ben-yomo pot, `forbidden` with opposite).
- Direct conflict (e.g. dairy food in meat pot, or kosher food in non-kosher pot):
  - If no taste transfers (`cold` without charif/soaking, `kliShlishi`, or Sephardi glass): `permittedLechatchilah` (after rinsing).
  - If taste transfers and `ratioAtLeast60`: `permittedBediavad`.
  - If taste transfers and `!benYomo` (`aino ben yomo` -> `noten ta'am lifgam`, Avodah Zarah 67b) and `!isDavarCharif`: `permittedBediavad` (food permitted after the fact; pot still requires kashering).
  - Otherwise (hot `benYomo` conflict without 60:1, or `isDavarCharif` reviving taste): `forbidden`. -/
def evaluateUtensilTransfer (c : UtensilTransferCase) : UtensilContactVerdict :=
  if c.isSecondaryNatBarNat && c.foodStatus == .pareve && (c.vesselStatus == .meat || c.vesselStatus == .dairy) then
    if !tasteTransfersFromVessel c then
      .permittedLechatchilah
    else if c.isDavarCharif && c.benYomo then
      .forbidden
    else
      match c.tradition with
      | .sephardiMechaber => .permittedLechatchilah
      | .ashkenaziRema => .permittedBediavad
  else if !statusesConflict c.vesselStatus c.foodStatus then
    .permittedLechatchilah
  else if !tasteTransfersFromVessel c then
    .permittedLechatchilah
  else if c.ratioAtLeast60 then
    .permittedBediavad
  else if !c.benYomo && !c.isDavarCharif then
    .permittedBediavad
  else
    .forbidden

/-- Required kashering method following `kebol'o kach polto` (Avodah Zarah 75b–76a, Pesachim 30a–b). -/
inductive KasheringMethod where
  | noKasheringNeeded
  | coldRinse
  | iruyBoilingWater
  | hagalahBoilingSubmersion
  | libunKal
  | libunChamurGlowingFire
  | cannotBeKashered
  deriving DecidableEq, Repr, Inhabited

/-- Determine the required kashering method for a vessel by material, tradition, and how it absorbed non-kosher/conflicting taste. -/
def kasheringMethodOf
    (trad : KashrutTradition)
    (mat : VesselMaterial)
    (absorbedHeat : HeatLevel) : KasheringMethod :=
  match mat with
  | .earthenware =>
    match absorbedHeat with
    | .cold => .coldRinse
    | _ => .cannotBeKashered
  | .glass =>
    match trad with
    | .sephardiMechaber => .coldRinse
    | .ashkenaziRema =>
      match absorbedHeat with
      | .cold => .coldRinse
      | _ => .cannotBeKashered
  | .metal | .wood | .stone =>
    match absorbedHeat with
    | .cold => .coldRinse
    | .kliShlishi => .coldRinse
    | .kliSheni => .iruyBoilingWater
    | .iruyKliRishon => .iruyBoilingWater
    | .kliRishon => .hagalahBoilingSubmersion
    | .directFire =>
      if mat == .metal then .libunChamurGlowingFire else .cannotBeKashered

/-- Immersion of new food utensils acquired from a non-Jew (`Tevilat Keilim`, Avodah Zarah 75b). -/
inductive TevilahRequirement where
  | requiredTorahWithBracha     -- Metal food utensils (Numbers 31:23)
  | requiredRabbinicWithBracha  -- Glass food utensils (Avodah Zarah 75b)
  | exempt                      -- Wood, stone, unglazed earthenware
  deriving DecidableEq, Repr, Inhabited

def tevilatKeilimRequirement (mat : VesselMaterial) : TevilahRequirement :=
  match mat with
  | .metal => .requiredTorahWithBracha
  | .glass => .requiredRabbinicWithBracha
  | .wood | .stone | .earthenware => .exempt

/-- Waiting hours required after eating meat before dairy (Chullin 105a: Mar Ukva `le'se'udata acharita`, Rambam Ma'achalot Asurot 9:28, Shulchan Aruch YD 89:1). -/
inductive WaitingCustom where
  | rambamShulchanAruch6h   -- Standard 6 hours
  | german3h                -- Yekke custom: 3 hours
  | dutch1h                 -- Rema / Dutch custom: 1 hour
  deriving DecidableEq, Repr, Inhabited

def requiredMeatToMilkWaitHours (c : WaitingCustom) : Nat :=
  match c with
  | .rambamShulchanAruch6h => 6
  | .german3h => 3
  | .dutch1h => 1

/-- Whether dairy may be eaten after meat given elapsed hours, or meat after regular (non-hard) dairy after mouth rinse (`kinuach ve'hadachah`, Chullin 105a). -/
def canEatMilkAfterMeat (c : WaitingCustom) (hoursElapsed : Nat) : Bool :=
  hoursElapsed >= requiredMeatToMilkWaitHours c

def canEatMeatAfterDairy (isHardAgedCheese : Bool) (rinsedAndCleanedMouth : Bool) (hoursElapsed : Nat) (c : WaitingCustom) : Bool :=
  if isHardAgedCheese then
    hoursElapsed >= requiredMeatToMilkWaitHours c
  else
    rinsedAndCleanedMouth

/-- Non-Jewish food decrees (`Bishul Akum`, `Pat Akum`, `Chalav Akum`, `Stam Yeinam`, Avodah Zarah 29b–38a). -/
inductive BishulAkumFood where
  | edibleRaw                -- Fruits, vegetables, water (never subject to bishul akum, AZ 38a)
  | unfitForRoyalTable       -- Not `oleh al shulchan melachim` (exempt from bishul akum, AZ 38a)
  | royalTableInedibleRaw    -- Meat, fish, eggs, rice, potatoes (subject to bishul akum)
  deriving DecidableEq, Repr, Inhabited

/-- Whether food cooked by a non-Jew is permitted under `Bishul Akum` rules (AZ 38a, SA YD 113).
Sephardi (Mechaber) requires a Jew to place the pot on the fire; Ashkenazi (Rema) permits if a Jew lit or turned on the fire. -/
def bishulAkumPermitted
    (trad : KashrutTradition)
    (food : BishulAkumFood)
    (jewPlacedFoodOnFire : Bool)
    (jewLitFire : Bool) : Bool :=
  match food with
  | .edibleRaw | .unfitForRoyalTable => true
  | .royalTableInedibleRaw =>
    match trad with
    | .sephardiMechaber => jewPlacedFoodOnFire
    | .ashkenaziRema => jewPlacedFoodOnFire || jewLitFire

/-- Wine touched by a non-Jew (`Stam Yeinam` vs. `Yayin Mevushal`, Avodah Zarah 29b–30a, SA YD 123:3). -/
def winePermittedAfterNonJewContact (isMevushal : Bool) (sealedDoubleSeal : Bool) : Bool :=
  isMevushal || sealedDoubleSeal

/-- Blood removal (`Melichah` / `Tzliyah`, Chullin 113a, SA YD 69–73): liver requires broiling (`tzliyah`), regular meat may be salted (`melichah`) or broiled within 72 hours. -/
inductive BloodRemovalMethod where
  | saltingMelichah
  | broilingTzliyah
  | cookingDirectly
  deriving DecidableEq, Repr, Inhabited

def bloodRemovalValid (isLiver : Bool) (hoursSinceShechita : Nat) (method : BloodRemovalMethod) : Bool :=
  match method with
  | .cookingDirectly => false
  | .broilingTzliyah => true
  | .saltingMelichah => (!isLiver) && (hoursSinceShechita < 72)

/-- Egg blood spot rules (`Dam b'Beitzah`, Chullin 64b, SA YD 66:3–8):
Fertilized embryo blood forbids the entire egg; in unfertilized commercial eggs, Sephardi Mechaber permits after removing the spot while Ashkenazi Rema customarily discards the whole egg. -/
def eggWithBloodSpotPermitted (trad : KashrutTradition) (isFertilizedEgg : Bool) (bloodSpotRemoved : Bool) : Bool :=
  if isFertilizedEgg then
    false
  else
    match trad with
    | .sephardiMechaber => bloodSpotRemoved
    | .ashkenaziRema => false

/-- Insects and produce inspection (`Tola'im`, Makkot 16b, SA YD 84):
Microscopic organisms invisible to the naked eye are permitted (`lo nitnah Torah l'malachei hasharet`);
produce with common visible infestation (`mi'ut hamatzui`) requires inspection before eating. -/
def producePermittedWithoutChecking (visibleToNakedEye : Bool) (commonInfestationMiutHaMatzui : Bool) : Bool :=
  (!visibleToNakedEye) || (!commonInfestationMiutHaMatzui)

/-- Fish and meat danger prohibition (`Sakanah`, Pesachim 76b, SA YD 116:2), and fish with dairy dispute (YD 87:3). -/
def fishAndMeatTogetherPermitted (cookedOrEatenSimultaneously : Bool) (rinsedMouthAndHandsBetween : Bool) : Bool :=
  (!cookedOrEatenSimultaneously) && rinsedMouthAndHandsBetween

def fishAndDairyTogetherPermitted (trad : KashrutTradition) : Bool :=
  match trad with
  | .sephardiMechaber => false  -- Beit Yosef stringency on fish + milk
  | .ashkenaziRema => true      -- Rema / Taz / Shach permit fish + dairy

/-- `Marit Ayin` with pareve dairy substitutes (e.g. almond/soy/oat milk or vegan cheese with meat, Ketubot 60a, SA YD 87:3):
Permitted when clearly identifiable as pareve or widely recognized as a common plant substitute. -/
def pareveSubstituteWithMeatPermitted (clearlyIdentifiableOrCommonPlantSubstitute : Bool) : Bool :=
  clearlyIdentifiableOrCommonPlantSubstitute

/-- Shared oven (`Zeiah` steam transfer, SA YD 92:8, 108):
Baking meat and dairy in the same oven simultaneously without double-wrapping is prohibited; sequential use after cleaning and burn-off (`libun kal`) or 24h + heat cycle is permitted. -/
def sharedOvenUsePermitted
    (bakedSimultaneously : Bool)
    (doubleWrappedSealed : Bool)
    (ovenCleanAnd24hOrBurnOffCompleted : Bool) : Bool :=
  if bakedSimultaneously then
    doubleWrappedSealed
  else
    ovenCleanAnd24hOrBurnOffCompleted

end Talmud.Semantics.Kashrut
