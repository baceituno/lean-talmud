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

end Talmud.Semantics.CivilLaw
