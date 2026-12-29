import Talmud.Kernel.Basic

/-!
# Semantic Kernel 7: Laws of Shabbat and Eruvin

A closed, decidable model of the 39 Avot Melachot (Mishnah Shabbat 7:2, 73a), the four Shabbat
domains and carrying (`hotza'ah`, Shabbat 2a, 6a, 96b), intent/manner distinctions
(`melacha she'einah tzrichah legufah`, `davar she'eino mitkaven`, `pesik reisha`, `shinui`,
`mekalkel`), `muktzeh`, and `pikuach nefesh` (Yoma 85b).
-/

namespace Talmud.Semantics.Shabbat

/-- The 39 primary categories of creative labor prohibited on Shabbat (Mishnah Shabbat 7:2, 73a). -/
inductive Melacha where
  | zorea | choresh | kotzer | meamer | dash | zoreh | borer | tochen | meraked | lash | ofeh
  | gozez | melaben | menapetz | tzovea | toveh | meisech | osehShteiBateiNirin | oreg | potzea
  | kosher | matir | tofer | korea | tzad | shochet | mafshit | meabed | memachek | mesartet
  | mechatech | kotev | mochek | boneh | soter | mechabeh | mavir | makehBepatish | hotzaah
  deriving DecidableEq, Repr, Inhabited

def allMelachot : List Melacha :=
  [ .zorea, .choresh, .kotzer, .meamer, .dash, .zoreh, .borer, .tochen, .meraked, .lash, .ofeh,
    .gozez, .melaben, .menapetz, .tzovea, .toveh, .meisech, .osehShteiBateiNirin, .oreg, .potzea,
    .kosher, .matir, .tofer, .korea, .tzad, .shochet, .mafshit, .meabed, .memachek, .mesartet,
    .mechatech, .kotev, .mochek, .boneh, .soter, .mechabeh, .mavir, .makehBepatish, .hotzaah ]

/-- The four halakhic domains for carrying on Shabbat (Shabbat 6a). -/
inductive ShabbatDomain where
  | reshutHayachid   -- Private domain (enclosed >= 4x4 tefachim, walls >= 10 tefachim)
  | reshutHarabim    -- Public domain (wide thoroughfare >= 16 amot)
  | karmelit         -- Rabbinic semi-public domain
  | makomPatur       -- Exempt area (< 4x4 tefachim, height >= 3 tefachim)
  deriving DecidableEq, Repr, Inhabited

/-- Tannaitic dispute governing Shabbat intent and muktzeh (Shabbat 29b, 41b, 93b, 105b). -/
inductive ShabbatShitta where
  | rYehudah   -- Strict: `melacha she'einah tzrichah legufah` liable, `davar she'eino mitkaven` forbidden, broader muktzeh
  | rShimon    -- Lenient: `melacha she'einah tzrichah legufah` exempt (rabbinic), `davar she'eino mitkaven` permitted, narrow muktzeh
  deriving DecidableEq, Repr, Inhabited

/-- Mental state and manner of performing a melacha. -/
inductive MelachaIntent where
  | standardIntended        -- Normal, intentional, constructive performance
  | einahTzrichahLegufah    -- Performed for a secondary purpose (e.g. digging a pit just for dirt)
  | davarSheinoMitkaven     -- Unintended possible side-effect (not inevitable)
  | pesikReisha             -- Unintended but inevitable side-effect, desired/neutral
  | pesikReishaDeloNichaLei -- Unintended inevitable side-effect, actively undesired
  | mekalkel                -- Purely destructive with no constructive intent
  | shinui                  -- Performed in an unusual manner (`kele'achar yad`)
  | shenayimSheasuha        -- Two people jointly perform an act one person could do alone
  deriving DecidableEq, Repr, Inhabited

/-- Halakhic status of an act on Shabbat. -/
inductive ShabbatVerdict where
  | permitted
  | rabbinicProhibition   -- Patur aval assur (exempt from chatat, rabbinically forbidden)
  | torahLiable           -- Chayav chatat / Torah violation
  | requiredPikuachNefesh -- Mandatory to save human life (Yoma 85b)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a Shabbat melacha under `shitta`, `intent`, and `pikuachNefesh`. -/
def evaluateMelacha
    (s : ShabbatShitta)
    (intent : MelachaIntent)
    (pikuachNefesh : Bool) : ShabbatVerdict :=
  if pikuachNefesh then
    .requiredPikuachNefesh
  else
    match intent with
    | .standardIntended => .torahLiable
    | .pesikReisha => .torahLiable
    | .einahTzrichahLegufah =>
      match s with
      | .rYehudah => .torahLiable
      | .rShimon => .rabbinicProhibition
    | .davarSheinoMitkaven =>
      match s with
      | .rYehudah => .rabbinicProhibition
      | .rShimon => .permitted
    | .pesikReishaDeloNichaLei => .rabbinicProhibition
    | .mekalkel => .rabbinicProhibition
    | .shinui => .rabbinicProhibition
    | .shenayimSheasuha => .rabbinicProhibition

/-- Evaluate carrying (`hotza'ah` / `hachnasah`) between two domains (Shabbat 2a, 6a, 96b).
- Moving between `reshutHayachid` and `reshutHarabim` with complete `akirah` and `hanachah` is Torah liable.
- Moving within `reshutHarabim` >= 4 amot is Torah liable (`movedFourAmot`).
- Moving to/from `karmelit` is rabbinically prohibited (unless covered by a valid `eruv`).
- Moving to/from `makomPatur` is permitted.
- Moving within a single `reshutHayachid` (or shared courtyard with valid `eruv`) is permitted. -/
def evaluateCarry
    (fromDom toDom : ShabbatDomain)
    (movedFourAmotInSame : Bool)
    (completeAkirahHanachah : Bool)
    (validEruv : Bool)
    (pikuachNefesh : Bool) : ShabbatVerdict :=
  if pikuachNefesh then
    .requiredPikuachNefesh
  else if fromDom == .makomPatur || toDom == .makomPatur then
    .permitted
  else if fromDom == toDom then
    match fromDom with
    | .reshutHayachid => .permitted
    | .makomPatur => .permitted
    | .reshutHarabim =>
      if movedFourAmotInSame then
        if completeAkirahHanachah then .torahLiable else .rabbinicProhibition
      else
        .permitted
    | .karmelit =>
      if movedFourAmotInSame && !validEruv then .rabbinicProhibition else .permitted
  else
    match fromDom, toDom with
    | .reshutHayachid, .reshutHarabim | .reshutHarabim, .reshutHayachid =>
      if completeAkirahHanachah then .torahLiable else .rabbinicProhibition
    | .karmelit, _ | _, .karmelit =>
      if validEruv && (fromDom == .reshutHayachid || toDom == .reshutHayachid) then
        .permitted
      else
        .rabbinicProhibition
    | _, _ => .permitted

/-- Muktzeh categories (Shabbat 44a–47a, 122b–128b). -/
inductive MuktzehCategory where
  | notMuktzeh
  | keliShemelachtoLeheter  -- Utensil used for permitted work
  | keliShemelachtoLeissur  -- Utensil used for prohibited work (e.g. hammer)
  | machmatGufu             -- Intrinsically non-utensil (e.g. stones, money)
  | machmatChesronKis       -- Expensive/fragile tool set aside from ordinary use
  | nolad                   -- Newly created on Shabbat (e.g. egg laid on Shabbat)
  deriving DecidableEq, Repr, Inhabited

inductive MovePurpose where
  | forPermittedUse   -- Letzorech gufo
  | forItsSpace       -- Letzorech mekomo
  | toProtectFromLoss -- Mechamat tzel / loss
  | noNeed
  deriving DecidableEq, Repr, Inhabited

/-- Whether moving an item is permitted under standard Muktzeh rules (Shabbat 123b–124a). -/
def canMoveMuktzeh (s : ShabbatShitta) (cat : MuktzehCategory) (purpose : MovePurpose) : Bool :=
  match cat with
  | .notMuktzeh => true
  | .keliShemelachtoLeheter =>
    match purpose with
    | .noNeed => false
    | _ => true
  | .keliShemelachtoLeissur =>
    match purpose with
    | .forPermittedUse | .forItsSpace => true
    | .toProtectFromLoss | .noNeed => false
  | .machmatGufu | .machmatChesronKis => false
  | .nolad =>
    match s with
    | .rYehudah => false
    | .rShimon => purpose == .forPermittedUse || purpose == .forItsSpace

/-- Cooking (`Bishul`) on Shabbat (Shabbat 38b–42b, 145b, SA OC 318). -/
inductive ShabbatVesselStage where
  | kliRishonOnFire   -- Pot directly on heat source
  | kliRishonOffFire  -- Hot pot removed from fire (still >= yad soledet bo)
  | iruyKliRishon     -- Pouring hot stream from kli rishon (cooks outer peel `kedei kelipah`)
  | kliSheni          -- Secondary vessel (generally does not cook except `kalei habishul`)
  | kliShlishi        -- Third vessel (permitted even for delicate items like tea per common ruling)
  deriving DecidableEq, Repr, Inhabited

inductive FoodCookingState where
  | raw
  | partiallyCooked
  | fullyCookedDry     -- `Ein bishul achar bishul` for dry foods (Shabbat 145b)
  | fullyCookedLiquid  -- Mechaber permits reheating; Rema forbids if cooled below `yad soledet bo`
  | bakedOrRoastedDry  -- Dispute on `bishul achar afiyah` (Rema stringent in kli rishon/iruy)
  deriving DecidableEq, Repr, Inhabited

inductive ShabbatCookingCustom where
  | sephardiMechaber
  | ashkenaziRema
  deriving DecidableEq, Repr, Inhabited

/-- Evaluates whether placing/heating food in `vessel` at >= `yad soledet bo` is permitted on Shabbat (SA OC 318:4–15). -/
def evaluateShabbatCooking
    (custom : ShabbatCookingCustom)
    (vessel : ShabbatVesselStage)
    (state : FoodCookingState)
    (isKaleiHaBishul : Bool)      -- Easily cooked items (e.g. raw tea leaves, raw fish/egg)
    (stillHotYadSoledet : Bool) : ShabbatVerdict :=
  match state with
  | .raw | .partiallyCooked =>
    match vessel with
    | .kliRishonOnFire | .kliRishonOffFire => .torahLiable
    | .iruyKliRishon => .torahLiable
    | .kliSheni => if isKaleiHaBishul then .rabbinicProhibition else .permitted
    | .kliShlishi => .permitted
  | .fullyCookedDry =>
    match vessel with
    | .kliRishonOnFire => .rabbinicProhibition -- Direct placing on fire (`chazarah`/`shehiyah` issue)
    | _ => .permitted                         -- `Ein bishul achar bishul` in dry food
  | .fullyCookedLiquid =>
    if stillHotYadSoledet then
      match vessel with
      | .kliRishonOnFire => .rabbinicProhibition
      | _ => .permitted
    else
      match custom with
      | .sephardiMechaber =>
        match vessel with
        | .kliRishonOnFire => .rabbinicProhibition
        | _ => .permitted
      | .ashkenaziRema =>
        match vessel with
        | .kliRishonOnFire | .kliRishonOffFire | .iruyKliRishon => .torahLiable
        | .kliSheni | .kliShlishi => .permitted
  | .bakedOrRoastedDry =>
    match custom with
    | .sephardiMechaber =>
      match vessel with
      | .kliRishonOnFire => .rabbinicProhibition
      | _ => .permitted
    | .ashkenaziRema =>
      match vessel with
      | .kliRishonOnFire | .kliRishonOffFire | .iruyKliRishon => .rabbinicProhibition
      | .kliSheni | .kliShlishi => .permitted

/-- Returning a pot to a covered blech (`Chazarah`, Shabbat 36b–38b, SA OC 253:2). -/
def chazarahPermitted
    (heatSourceCovered : Bool)
    (foodFullyCooked : Bool)
    (stillWarm : Bool)
    (neverSetDownOnCounter : Bool)
    (intendedToReturn : Bool) : Bool :=
  heatSourceCovered && foodFullyCooked && stillWarm && neverSetDownOnCounter && intendedToReturn

/-- Insulating a pot (`Hatmanah`, Shabbat 34a, 47b–51a, SA OC 257):
Never permitted in heat-adding material (`mosif hevel`), even before Shabbat;
heat-retaining insulation (`eino mosif hevel`) permitted before Shabbat, forbidden on Shabbat itself. -/
def hatmanahPermitted (beforeShabbat : Bool) (addsHeatMosifHevel : Bool) : Bool :=
  beforeShabbat && (!addsHeatMosifHevel)

/-- Selecting / Sorting (`Borer`, Shabbat 74a, SA OC 319:1–4):
Permitted ONLY if all 3 conditions hold: (1) good from bad (`ochel mitoch pesolet`), (2) by hand (`b'yad`), (3) for immediate use (`miyad`). -/
def borerPermitted
    (goodFromBadOchelMitochPesolet : Bool)
    (byHandNotUtensil : Bool)
    (forImmediateUseMiyad : Bool) : Bool :=
  goodFromBadOchelMitochPesolet && byHandNotUtensil && forImmediateUseMiyad

/-- Instructing a non-Jew on Shabbat (`Amirah l'Akum`, Shabbat 121a, 150a, SA OC 307:5).
Permitted for `pikuach nefesh`, or via `shvut dishvut` (asking a non-Jew to perform a Rabbinic prohibition) for a mitzvah, sick person, or great need. -/
def amirahLAkumPermitted
    (pikuachNefesh : Bool)
    (isRabbinicOnlyNotTorah : Bool)
    (forMitzvahOrIllnessOrGreatNeed : Bool) : Bool :=
  pikuachNefesh || (isRabbinicOnlyNotTorah && forMitzvahOrIllnessOrGreatNeed)

/-- Shabbat walking boundary (`Techum Shabbat`, Eruvin 17b, 48a, SA OC 397):
Within 2,000 amot permitted (or 4,000 with `eruv techumin`); >2,000 Rabbinic; >24,000 (12 mil) Torah per Rambam. -/
def evaluateTechum (distanceAmot : Nat) (hasEruvTechumin : Bool) : ShabbatVerdict :=
  let limit := if hasEruvTechumin then 4000 else 2000
  if distanceAmot <= limit then
    .permitted
  else if distanceAmot <= 24000 then
    .rabbinicProhibition
  else
    .torahLiable

/-- Electricity and timers on Shabbat (`Mav'ir`, `Boneh`, `Makeh b'Patish`, `Grama`, SA OC 252, Igrot Moshe, Chazon Ish). -/
inductive ElectricAction where
  | turnOnIncandescentBulb     -- Glowing filament (`mav'ir` Torah violation)
  | turnOnLedOrElectronicSwitch -- Closing circuit (`boneh` / `molid` / `makeh b'patish`)
  | preShabbatTimerShaonShabbat -- Device turns on/off automatically via timer set before Shabbat
  | indirectGramaForGreatLoss   -- True indirect `grama` mechanism in pressing need/medical setting
  deriving DecidableEq, Repr, Inhabited

def evaluateShabbatElectricity (act : ElectricAction) (pikuachNefesh : Bool) : ShabbatVerdict :=
  if pikuachNefesh then
    .requiredPikuachNefesh
  else
    match act with
    | .turnOnIncandescentBulb => .torahLiable
    | .turnOnLedOrElectronicSwitch => .rabbinicProhibition
    | .preShabbatTimerShaonShabbat => .permitted
    | .indirectGramaForGreatLoss => .permitted

/-- Medicine and healing on Shabbat (`Refuah b'Shabbat`, Shabbat 53b, 109b, SA OC 328). -/
inductive IllnessSeverity where
  | lifeThreateningSakanah       -- `Choleh sheyesh bo sakanah`: Torah melachah mandatory
  | bedriddenOrWholeBodyNonFatal -- `Choleh she'ein bo sakanah`: medicine permitted; Rabbinic via shinui/non-Jew
  | minorAcheMeichush            -- Minor discomfort: taking medicine prohibited (`shchikat samamanim`), except regular food/healthy preventative
  deriving DecidableEq, Repr, Inhabited

def takingMedicineOnShabbatPermitted (sev : IllnessSeverity) (isRegularFoodNotMedicine : Bool) : Bool :=
  match sev with
  | .lifeThreateningSakanah => true
  | .bedriddenOrWholeBodyNonFatal => true
  | .minorAcheMeichush => isRegularFoodNotMedicine

/-- Kiddush and Havdalah rules (Pesachim 100b–106b, SA OC 271–299). -/
def kiddushValid (hasWineOrChallah : Bool) (volumeAtLeastReviit : Bool) (followedByMealAtSamePlace : Bool) : Bool :=
  hasWineOrChallah && volumeAtLeastReviit && followedByMealAtSamePlace

/-- Whether eating or drinking (other than plain water before Havdalah) is permitted before Kiddush or Havdalah (SA OC 271:4, 299:1). -/
def eatingBeforeKiddushOrHavdalahPermitted (isPlainWaterBeforeHavdalah : Bool) (medicalNeed : Bool) : Bool :=
  isPlainWaterBeforeHavdalah || medicalNeed

/-- Havdalah components required at the conclusion of Shabbat vs. Yom Tov (Pesachim 103a, SA OC 296–298, 491). -/
def havdalahRequiresSpicesAndFire (exitingShabbat : Bool) : Bool :=
  exitingShabbat

/-- Knots on Shabbat (`Kosher` / `Matir`, Shabbat 111b–113a, SA OC 317):
A single bow on top of a single knot (standard shoelace) intended to be untied within 24 hours is permitted; permanent double knots are prohibited. -/
def knotOnShabbatPermitted (isDoublePermanentKnot : Bool) (intendedToStayOver24Hours : Bool) : Bool :=
  (!isDoublePermanentKnot) && (!intendedToStayOver24Hours)

/-- Eruv Chatzerot for carrying within a shared residential courtyard/city (Eruvin 2a, 59a, SA OC 366, 382). -/
def eruvChatzerotValid (hasEnclosureTzuratHaPetach : Bool) (hasSharedFoodEruv : Bool) (hasSecularLeaseSechirutReshut : Bool) : Bool :=
  hasEnclosureTzuratHaPetach && hasSharedFoodEruv && hasSecularLeaseSechirutReshut

/-- Maximum area (in square amot) of a non-residential enclosure (`karpaf shelo hukaf ledirah`)
in which carrying is permitted: 2 `beit se'ah` = 5,000 square amot (Eruvin 23a–23b, SA OC 358:1). -/
def twoBeitSeahSqAmot : Nat := 5000

/-- Classical halakhic dispute (`machloket poskim`) over whether a modern landscaped urban public park
(with paths, benches, lighting, and regular daily recreational visitors, but without residential dwellings inside)
counts as enclosed for residential use (`hukaf ledirah`) or as a disqualifying `karpaf` (> 2 `beit se'ah`, Eruvin 23a–25b, SA OC 358:1–9). -/
inductive KarpafParkShitta where
  | stringentPoskim -- e.g., Chazon Ish / strict reading of SA OC 358:1 & MB 358:59: open parkland without dwellings remains `lo hukaf ledirah` (a disqualifying `karpaf`) if > 5,000 sq amot
  | lenientPoskim   -- e.g., poskim treating actively developed urban parks used daily by residents for recreation (`tashmish dirah`) and enclosed for park visitors as `hukaf ledirah` (not a disqualifying `karpaf`)
  deriving DecidableEq, Repr, Inhabited

/-- Type of enclosed area evaluated for `karpaf` status under Eruvin 23a–25b and SA OC 358. -/
inductive EnclosedAreaKind where
  | residentialCourtyardOrCity -- Enclosed for actual dwelling (`hukaf ledirah`): never a disqualifying `karpaf`
  | unbuiltFieldOrWoodland     -- Open agricultural field, woods, or wasteland (`lo hukaf ledirah`): disqualifying `karpaf` if > 2 `beit se'ah` (5,000 sq amot)
  | landscapedPublicPark       -- Modern urban public park with paths/benches/daily visitors: disputed (`KarpafParkShitta`) when > 5,000 sq amot
  deriving DecidableEq, Repr, Inhabited

/-- Whether an enclosed area is classified as a disqualifying `karpaf` (`karpaf shelo hukaf ledirah` > 2 `beit se'ah`,
Eruvin 23a–25b, SA OC 358:1–9), which is treated like a `karmelit` (carrying > 4 amot prohibited) and invalidates an eruv
unless excluded or breached (> 10 amot) and re-enclosed for residential use (SA OC 358:2). -/
def isDisqualifyingKarpaf
    (shitta : KarpafParkShitta)
    (areaKind : EnclosedAreaKind)
    (areaSqAmot : Nat)
    (enclosedBeforeUseHukafVeAcharKachNityashev : Bool) : Bool :=
  if areaSqAmot <= twoBeitSeahSqAmot then
    false
  else if enclosedBeforeUseHukafVeAcharKachNityashev then
    true
  else
    match areaKind with
    | .residentialCourtyardOrCity => false
    | .unbuiltFieldOrWoodland => true
    | .landscapedPublicPark =>
        match shitta with
        | .stringentPoskim => true
        | .lenientPoskim => false

/-- Complete Eruv validity check incorporating BOTH the standard `eruv chatzerot` prerequisites
(walls/`tzurat hapetach`, shared food, `sechirat reshut`) AND the `karpaf` check (Eruvin 23a–25b, SA OC 358, 366, 382):
if an unexcluded enclosed area inside the eruv is a disqualifying `karpaf`, the eruv does NOT permit carrying there. -/
def eruvPermitsCarryingInArea
    (shitta : KarpafParkShitta)
    (areaKind : EnclosedAreaKind)
    (areaSqAmot : Nat)
    (enclosedBeforeUse : Bool)
    (hasEnclosureTzuratHaPetach : Bool)
    (hasSharedFoodEruv : Bool)
    (hasSecularLeaseSechirutReshut : Bool) : Bool :=
  eruvChatzerotValid hasEnclosureTzuratHaPetach hasSharedFoodEruv hasSecularLeaseSechirutReshut &&
  (!isDisqualifyingKarpaf shitta areaKind areaSqAmot enclosedBeforeUse)

/-- Authority-split theorem (Eruvin 23a–25b, SA OC 358:1–9): for a landscaped public park larger than 2 `beit se'ah` (e.g., 6,000 sq amot)
enclosed for park use, whether it is classified as a disqualifying `karpaf` — and whether an eruv permits carrying inside it —
depends explicitly on `KarpafParkShitta`. -/
theorem publicParkKarpafDispute :
    isDisqualifyingKarpaf .stringentPoskim .landscapedPublicPark 6000 false = true ∧
    isDisqualifyingKarpaf .lenientPoskim .landscapedPublicPark 6000 false = false ∧
    eruvPermitsCarryingInArea .stringentPoskim .landscapedPublicPark 6000 false true true true = false ∧
    eruvPermitsCarryingInArea .lenientPoskim .landscapedPublicPark 6000 false true true true = true := by
  decide +kernel

/-- Competing halakhic categorizations of closing an electrical circuit on Shabbat (Chazon Ish OC 50:9 vs. R. Shlomo Zalman Auerbach Minchat Shlomo 1:9 & Igrot Moshe OC 4:84–85). -/
inductive ElectricityShitta where
  | chazonIshBoneh
  | rShlomoZalmanAndIgrotMoshe
  deriving DecidableEq, Repr, Inhabited

inductive ElectricityMelachahBasis where
  | fireMavir
  | constructionBoneh
  | rabbinicCircuitOnly
  deriving DecidableEq, Repr, Inhabited

def electricityMelachahCategory (shitta : ElectricityShitta) (hasIncandescentFilament : Bool) : ElectricityMelachahBasis :=
  match shitta with
  | .chazonIshBoneh => if hasIncandescentFilament then .fireMavir else .constructionBoneh
  | .rShlomoZalmanAndIgrotMoshe => if hasIncandescentFilament then .fireMavir else .rabbinicCircuitOnly

end Talmud.Semantics.Shabbat
