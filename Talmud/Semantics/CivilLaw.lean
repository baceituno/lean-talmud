import Talmud.Kernel.Basic

/-!
# Semantic Kernel 12: Civil, Commercial, Property, and Judicial Law (Bava Metzia, Bava Batra, Sanhedrin)

A closed, decidable model of the Four Guardians (`Arba'ah Shomrim`, Bava Metzia 93a–95a),
lost property and `yeiush shelo midaat` (Abaye vs. Rava, Bava Metzia 21b), price fraud (`Ona'ah`,
Bava Metzia 49b–50b), `Ribbit` (interest), and Sanhedrin judicial quorums & voting rules
(Sanhedrin 2a, 17a, 40a).
-/

namespace Talmud.Semantics.CivilLaw

/-- The Four Guardians (Mishnah Bava Metzia 7:8, 93a). -/
inductive GuardianType where
  | shomerChinam   -- Unpaid custodian: liable only for negligence
  | shomerSachar   -- Paid custodian: liable for negligence + theft/loss; exempt for ones
  | socher         -- Renter: disputed between R. Meir (unpaid) and R. Yehudah (paid)
  | shoel          -- Borrower: liable even for unavoidable accident (`ones`), except normal wear (`meitah machmat melacha`)
  deriving DecidableEq, Repr, Inhabited

inductive LossEvent where
  | peshiah               -- Negligence
  | geneivahVeaveidah     -- Theft or loss
  | ones                  -- Unavoidable accident (force majeure)
  | meitahMachmatMelacha  -- Normal wear / death during authorized work
  deriving DecidableEq, Repr, Inhabited

inductive GuardianShitta where
  | rYehudah  -- Halakha: renter (`socher`) has the liability of a paid guardian (`shomer sachar`)
  | rMeir     -- Renter (`socher`) has the liability of an unpaid guardian (`shomer chinam`)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a guardian is financially liable (`be'alav imo` — Exodus 22:14 — exempts all four guardians!). -/
def guardianLiable
    (s : GuardianShitta)
    (g : GuardianType)
    (ev : LossEvent)
    (ownerWorkingWithHimBealavImo : Bool) : Bool :=
  if ownerWorkingWithHimBealavImo then
    false
  else
    let effective :=
      match g with
      | .socher =>
        match s with
        | .rYehudah => GuardianType.shomerSachar
        | .rMeir => GuardianType.shomerChinam
      | other => other
    match effective, ev with
    | .shomerChinam, .peshiah => true
    | .shomerChinam, _ => false
    | .shomerSachar, .peshiah | .shomerSachar, .geneivahVeaveidah => true
    | .shomerSachar, _ => false
    | .shoel, .meitahMachmatMelacha => false
    | .shoel, _ => true
    | .socher, _ => false

/-- Lost property (`Hashavat Aveidah`) and Abaye vs. Rava on `yeiush shelo midaat` (Bava Metzia 21b). -/
inductive YeiushShitta where
  | abaye  -- Halakha: unconscious abandonment (`yeiush shelo midaat`) is NOT valid yeiush
  | rava   -- Unconscious abandonment IS valid yeiush
  deriving DecidableEq, Repr, Inhabited

structure LostPropertyCase where
  hasIdentifyingMarkSiman : Bool
  ownerKnewOfLossBeforeFound : Bool
  ownerWouldDespairOnceAware : Bool
  foundInMajorityNonJewishPublic : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Whether the finder is obligated to announce and return the lost item. -/
def mustReturnLostProperty (s : YeiushShitta) (c : LostPropertyCase) : Bool :=
  if c.foundInMajorityNonJewishPublic then
    false
  else if !c.hasIdentifyingMarkSiman then
    if c.ownerKnewOfLossBeforeFound then
      false
    else
      match s with
      | .rava => false
      | .abaye => true  -- Yeiush shelo midaat lo havei yeiush!
  else
    if c.ownerKnewOfLossBeforeFound && c.ownerWouldDespairOnceAware then
      false
    else
      true

/-- Price fraud (`Ona'ah`, Bava Metzia 49b–50b): exact integer arithmetic comparing |paid - market| to 1/6 of market.
- Strictly less than 1/6: `mechilah` (sale valid, no refund)
- Exactly 1/6: `koneh umachzir ona'ah` (sale stands, overcharge refunded)
- Strictly greater than 1/6: `bitul mekach` (sale is voidable) -/
inductive OnaahVerdict where
  | validNoRefund
  | validRefundDifference
  | voidableSale
  deriving DecidableEq, Repr, Inhabited

def evaluateOnaah (marketPrice paidPrice : Nat) : OnaahVerdict :=
  let diff := if paidPrice >= marketPrice then paidPrice - marketPrice else marketPrice - paidPrice
  if 6 * diff < marketPrice then
    .validNoRefund
  else if 6 * diff == marketPrice then
    .validRefundDifference
  else
    .voidableSale

/-- Court quorum requirements (Mishnah Sanhedrin 1:1–5, 2a). -/
inductive JudicialCase where
  | monetaryStandard
  | capitalCase
  | tribeOrHighPriestOrFalseProphet
  deriving DecidableEq, Repr, Inhabited

def requiredJudges : JudicialCase → Nat
  | .monetaryStandard => 3
  | .capitalCase => 23
  | .tribeOrHighPriestOrFalseProphet => 71

/-- Capital conviction rule in a Sanhedrin of `panelSize` (Sanhedrin 2a, 17a, 40a):
- Acquittal requires a simple majority of 1.
- Conviction requires a majority of at least 2 (`guiltyVotes >= acquitVotes + 2`).
- Unanimous guilty vote (`guiltyVotes == panelSize`) ACQUITS the defendant (Sanhedrin 17a)! -/
def capitalConvictionValid (panelSize guiltyVotes : Nat) : Bool :=
  if panelSize < 23 || guiltyVotes > panelSize then
    false
  else if guiltyVotes == panelSize then
    false  -- Sanhedrin 17a: unanimous conviction without a single advocate acquits!
  else
    let acquitVotes := panelSize - guiltyVotes
    guiltyVotes >= acquitVotes + 2

/-- Modes of proprietary acquisition (`Kinyanim`, Kiddushin 26a, Bava Metzia 44a–47b, SA CM 189–200). -/
inductive AssetClass where
  | realEstateKarka
  | movableMetaltelin
  deriving DecidableEq, Repr, Inhabited

inductive KinyanMode where
  | kesefMoney
  | shtarDocument
  | chazakahPossessionAct
  | meshichahPulling
  | hagbahahLifting
  | chalipinSudarBarter
  | chatzerCourtyard
  deriving DecidableEq, Repr, Inhabited

/-- Under Rabbinic law (Bava Metzia 47b), `kesef` acquires land (not movables, where `meshichah`/`hagbahah` is required), while `chalipin` (`kinyan sudar`) acquires both. -/
def kinyanValid (asset : AssetClass) (mode : KinyanMode) : Bool :=
  match asset, mode with
  | .realEstateKarka, .kesefMoney => true
  | .realEstateKarka, .shtarDocument => true
  | .realEstateKarka, .chazakahPossessionAct => true
  | .realEstateKarka, .chalipinSudarBarter => true
  | .realEstateKarka, _ => false
  | .movableMetaltelin, .meshichahPulling => true
  | .movableMetaltelin, .hagbahahLifting => true
  | .movableMetaltelin, .chalipinSudarBarter => true
  | .movableMetaltelin, .chatzerCourtyard => true
  | .movableMetaltelin, _ => false

/-- Real estate presumptive ownership (`Chazakah`, Bava Batra 28a, 41a, SA CM 140):
Requires 3 consecutive unprotested years PLUS a valid underlying claim (`ta'anah`, e.g. purchase/gift). -/
def realEstateChazakahValid (unprotestedYears : Nat) (hasValidUnderlyingClaim : Bool) : Bool :=
  unprotestedYears >= 3 && hasValidUnderlyingClaim

/-- Prohibition of Interest (`Ribbit`, Bava Metzia 60b–75b, SA YD 160–177). -/
inductive RibbitVerdict where
  | permitted
  | rabbinicAvakRibbit
  | torahRibbitKetzutzah
  deriving DecidableEq, Repr, Inhabited

def evaluateRibbit
    (bothPartiesJewish : Bool)
    (hasValidHeterIska : Bool)
    (isStipulatedLoanInterest : Bool)
    (isIndirectOrLateDiscountBenefit : Bool) : RibbitVerdict :=
  if !bothPartiesJewish || hasValidHeterIska then
    .permitted
  else if isStipulatedLoanInterest then
    .torahRibbitKetzutzah
  else if isIndirectOrLateDiscountBenefit then
    .rabbinicAvakRibbit
  else
    .permitted

/-- Biblical order of inheritance (`Yerushah`, Numbers 27:8–11, Bava Batra 115a, SA CM 276):
Lower number = higher priority (1 = sons/descendants, 2 = daughters/descendants, 3 = father, 4 = brothers, 5 = sisters, 6 = paternal grandfather). -/
inductive HeirCategory where
  | sonOrDescendant
  | daughterOrDescendant
  | father
  | brotherOrDescendant
  | sisterOrDescendant
  | paternalGrandfather
  deriving DecidableEq, Repr, Inhabited

def inheritancePriorityRank : HeirCategory → Nat
  | .sonOrDescendant => 1
  | .daughterOrDescendant => 2
  | .father => 3
  | .brotherOrDescendant => 4
  | .sisterOrDescendant => 5
  | .paternalGrandfather => 6

/-- Firstborn son (`Bechor`) double portion (Deuteronomy 21:17, Bava Batra 122b, SA CM 278):
Applies ONLY to assets actually held in the father's possession at death (`muchzak`), NOT prospective receivables (`ra'ui`). -/
def bechorReceivesDoubleShare (assetInPossessionMuchzak : Bool) (isPaternalFirstbornSon : Bool) : Bool :=
  assetInPossessionMuchzak && isPaternalFirstbornSon

/-- Witness eligibility in monetary/judicial cases (`Edut`, Sanhedrin 24b–27b, SA CM 33–37). -/
def witnessEligible
    (isAdult : Bool)
    (isRelativeOfPartyOrJudge : Bool)
    (isFinanciallyInterestedNogea : Bool)
    (isKnownTransgressorRasha : Bool) : Bool :=
  isAdult && (!isRelativeOfPartyOrJudge) && (!isFinanciallyInterestedNogea) && (!isKnownTransgressorRasha)

/-- Theft restitution multiplier (`Kefel` & `Arba'ah v'Chamishah`, Bava Kamma 62b, 74b):
Voluntary confession (`modeh b'knas`) exempts from fines (1x principal); ordinary theft = 2x; slaughtered/sold sheep = 4x; slaughtered/sold ox = 5x. -/
inductive TheftType where
  | ordinaryItem
  | sheepSlaughteredOrSold
  | oxSlaughteredOrSold
  deriving DecidableEq, Repr, Inhabited

def theftRestitutionMultiplier (t : TheftType) (voluntaryConfessionBeforeWitnesses : Bool) : Nat :=
  if voluntaryConfessionBeforeWitnesses then
    1
  else
    match t with
    | .ordinaryItem => 2
    | .sheepSlaughteredOrSold => 4
    | .oxSlaughteredOrSold => 5

/-- Sabbatical debt cancellation (`Shemittat Kesafim` & `Pruzbul`, Shevi'it 10:2–4, Gittin 36a, SA CM 67). -/
def loanSurvivesShemittah (hasPruzbul : Bool) (holdsCollateralMashkon : Bool) (isStoreCreditNotLoan : Bool) : Bool :=
  hasPruzbul || holdsCollateralMashkon || isStoreCreditNotLoan

/-- Civil law of the kingdom (`Dina deMalchuta Dina`, Nedarim 28a, Bava Kamma 113a, SA CM 369):
Binding in civil/tax/commercial matters when applied non-discriminatorily and not contradicting ritual Torah law. -/
def dinaDeMalchutaBinding (isMonetaryOrTaxDomain : Bool) (appliedUniformly : Bool) (contradictsRitualTorahLaw : Bool) : Bool :=
  isMonetaryOrTaxDomain && appliedUniformly && (!contradictsRitualTorahLaw)

/-- Timely payment of employee wages (`Bal Talin`, Leviticus 19:13, Deuteronomy 24:15, Bava Metzia 110b–111a, SA CM 339):
Violated if the employee demanded payment on time, employer had available funds, no alternative payday was agreed, and payment passed the statutory deadline. -/
def balTalinViolated
    (workerDemandedPaymentOnTime : Bool)
    (employerHadFundsAvailable : Bool)
    (paidBeforeStatutoryDeadline : Bool)
    (alternativePaydayAgreed : Bool) : Bool :=
  workerDemandedPaymentOnTime && employerHadFundsAvailable && (!paidBeforeStatutoryDeadline) && (!alternativePaydayAgreed)

/-- Neighbor's right of first refusal on adjacent real estate (`Bar Metzra`, Bava Metzia 108a, SA CM 175):
Applies to standard land sales; exempt for gifts, urgent distress sales, or sales to orphans/widows. -/
def barMetzraRightApplies
    (isAdjacentNeighbor : Bool)
    (isStandardSaleNotGift : Bool)
    (matchesPriceAndTerms : Bool)
    (isUrgentDistressOrOrphanSale : Bool) : Bool :=
  isAdjacentNeighbor && isStandardSaleNotGift && matchesPriceAndTerms && (!isUrgentDistressOrOrphanSale)

/-- Judicial court oaths (`Shevuot HaDayanim`, Bava Metzia 3a, Shevuot 40b, SA CM 75, 87). -/
inductive CourtOathType where
  | noOathRequired
  | rabbinicShevuatHeset    -- Complete denial (`kofer bakol`)
  | torahOathModehBemiktzat -- Partial admission (`modeh bemiktzat`)
  | torahOathSingleWitness  -- Contradicting one valid witness (`ed echad`)
  deriving DecidableEq, Repr, Inhabited

def requiredCourtOath (partialAdmission : Bool) (oneValidWitness : Bool) (completeDenial : Bool) : CourtOathType :=
  if partialAdmission then
    .torahOathModehBemiktzat
  else if oneValidWitness then
    .torahOathSingleWitness
  else if completeDenial then
    .rabbinicShevuatHeset
  else
    .noOathRequired

/-- Litigating between Jews in secular courts (`Arka'ot`, Gittin 88b, SA CM 26:1–2):
Prohibited without a Beit Din permit (`heter arka'ot`), which is granted if the defendant refuses a Beit Din summons (`seruv`). -/
def secularCourtLitigationPermitted (bothPartiesJewish : Bool) (hasBeitDinPermitOrSeruv : Bool) : Bool :=
  (!bothPartiesJewish) || hasBeitDinPermitOrSeruv

/-- Commercial competition (`Hasagat Gevul`, Bava Batra 21b, SA CM 156:5):
Permitted unless an outsider completely destroys a local resident's livelihood (`posek chiyuto`) or violates a valid communal ordinance. -/
def commercialCompetitionPermitted (destroysLivelihoodPosekChiyuto : Bool) (violatesCommunalOrdinance : Bool) : Bool :=
  (!destroysLivelihoodPosekChiyuto) && (!violatesCommunalOrdinance)

/-- Five payments for bodily injury (`Chamishah Devarim`, Mishnah Bava Kamma 8:1, 83b, SA CM 420):
1. `Nezek` (depreciation), 2. `Tza'ar` (pain), 3. `Ripui` (medical bills), 4. `Shevet` (lost wages), 5. `Boshet` (humiliation, requires intent). -/
def boshetHumiliationLiable (actedIntentionallyToHarm : Bool) : Bool :=
  actedIntentionallyToHarm

/-- Visual privacy between neighbors (`Hezek Re'iyah`, Bava Batra 2a–3a, SA CM 154, 157):
Neighbors in a shared courtyard can compel building a 4-amah privacy wall (`hezek re'iyah shemei hezek`). -/
def canCompelPrivacyWall (isSharedCourtyard : Bool) (wallHeightAmot : Nat) : Bool :=
  isSharedCourtyard && wallHeightAmot < 4

/-- Borrower's defense to a lender's debt claim (`Ta'anat Halva'ah`, Bava Metzia 3a–3b, Shevuot 38b–41a, SA CM 70:1, 75:1–4, 82:1, 87:1). -/
inductive LoanDefense where
  | completeDenialKoferBakol       -- "I never borrowed at all" (`lo hayu devarim me'olam`): exempt from Torah oath; takes Rabbinic `shevuat heset`
  | fullRepaymentParati            -- "I borrowed and repaid in full" (`parati`): on an oral loan (`milveh al peh`), believed via `migo` (could have denied borrowing), exempt from Torah oath (`shevuat heset` only); on a documented loan (`milveh bishtar`), NOT believed
  | partialAdmissionModehBemiktzat -- "I owe only part of the loan" (whether "I borrowed less" or "I borrowed and repaid half"): NOT trusted without a Torah oath (`shevuat modeh bemiktzat`, Ex. 22:8); `migo` does NOT apply (Bava Metzia 3a–3b, SA CM 75:1–2, 87:1)
  | fullAdmissionModehBakol        -- Admits the entire claimed debt: must pay, no oath needed
  deriving DecidableEq, Repr, Inhabited

/-- Whether the principle of `Migo` ("he could have made a stronger winning claim") exempts the borrower from a Torah oath.
Crucially, `modeh bemiktzat` (partial admission) is an explicit Torah exception that OVERRIDES `migo`:
even though the borrower could have denied the whole loan or claimed full repayment, he is NOT trusted via `migo`
and is suspected of obfuscation (`ishtamutei`, Rabbah on Bava Metzia 3a), requiring a Biblical oath (Shevuot 38b–41a, SA CM 75:1–2, 87:1). -/
def migoExemptsFromTorahOath (defense : LoanDefense) (hasLoanDocumentShtar : Bool) (hasTwoWitnesses : Bool) : Bool :=
  if hasLoanDocumentShtar || hasTwoWitnesses then
    false
  else
    match defense with
    | .fullRepaymentParati => true
    | .completeDenialKoferBakol => false
    | .partialAdmissionModehBemiktzat => false
    | .fullAdmissionModehBakol => false

/-- Required oath for a borrower's loan defense (Bava Metzia 3a–3b, Shevuot 40b–41a, SA CM 70:1, 75:1–2, 82:1, 87:1). -/
def loanDefenseRequiredOath (defense : LoanDefense) (hasLoanDocumentShtar : Bool) : CourtOathType :=
  match defense with
  | .fullAdmissionModehBakol => .noOathRequired
  | .partialAdmissionModehBemiktzat => .torahOathModehBemiktzat
  | .completeDenialKoferBakol =>
      if hasLoanDocumentShtar then .noOathRequired else .rabbinicShevuatHeset
  | .fullRepaymentParati =>
      if hasLoanDocumentShtar then .noOathRequired else .rabbinicShevuatHeset

/-- Whether a borrower's defense is trusted without a Torah oath (`shevuat de'oraita`) on an oral loan (`milveh al peh`, no `shtar`):
- `fullRepaymentParati`: trusted without Torah oath (via `migo` of `lo hayu devarim me'olam`, subject only to Rabbinic `shevuat heset`, SA CM 70:1, 82:1).
- `completeDenialKoferBakol`: trusted against Torah oath (subject only to Rabbinic `shevuat heset`, SA CM 87:1).
- `partialAdmissionModehBemiktzat`: NOT trusted without a Biblical oath (`shevuat modeh bemiktzat`); `migo` does NOT apply (Bava Metzia 3a–3b, SA CM 75:1–2, 87:1).
- On a documented loan (`shtar`), `parati` without a receipt is NOT believed (`shtarach beyadi mai ba'i`, SA CM 82:2). -/
def borrowerDefenseTrustedWithoutTorahOath (defense : LoanDefense) (hasLoanDocumentShtar : Bool) : Bool :=
  if hasLoanDocumentShtar then
    false
  else
    match defense with
    | .fullRepaymentParati => true
    | .completeDenialKoferBakol => true
    | .partialAdmissionModehBemiktzat => false
    | .fullAdmissionModehBakol => false

/-- Fundamental Bavli theorem (Bava Metzia 3a–3b, SA CM 75:1–2, 87:1):
On an oral loan, full repayment (`parati`) is trusted via `migo` without a Torah oath,
whereas partial admission (`modeh bemiktzat`) does NOT receive `migo`, is NOT trusted without a Torah oath,
and requires a Biblical `shevuat modeh bemiktzat`. -/
theorem modehBemiktzatOverridesMigo :
    borrowerDefenseTrustedWithoutTorahOath .fullRepaymentParati false = true ∧
    migoExemptsFromTorahOath .fullRepaymentParati false false = true ∧
    borrowerDefenseTrustedWithoutTorahOath .partialAdmissionModehBemiktzat false = false ∧
    migoExemptsFromTorahOath .partialAdmissionModehBemiktzat false false = false ∧
    loanDefenseRequiredOath .partialAdmissionModehBemiktzat false = .torahOathModehBemiktzat := by
  decide +kernel

end Talmud.Semantics.CivilLaw
