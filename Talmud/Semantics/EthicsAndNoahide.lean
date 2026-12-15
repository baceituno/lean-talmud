import Talmud.Kernel.Basic

/-!
# Semantic Kernel 14: Universal Ethics, Seven Noahide Laws, Pikuach Nefesh, Speech, and Tzedakah

A closed, decidable model of the Seven Noahide Laws (Sanhedrin 56a–60a), the `Pikuach Nefesh`
vs. `Yehareg ve'al Ya'avor` hierarchy (Sanhedrin 74a, Yoma 85b), Lashon Hara / Motzi Shem Ra
(Arakhin 15b), and Tzedakah / Lifnei Iver (Ketubot 50a, Avodah Zarah 6b).
-/

namespace Talmud.Semantics.EthicsAndNoahide

/-- The Seven Universal Noahide Laws (`Sheva Mitzvot Bnei Noach`, Sanhedrin 56a). -/
inductive NoahideLaw where
  | idolatry
  | blasphemy
  | murder
  | forbiddenRelations
  | theft
  | limbFromLivingAnimal  -- Ever min hachai
  | courtsOfJustice       -- Dinim
  deriving DecidableEq, Repr, Inhabited

def allNoahideLaws : List NoahideLaw :=
  [.idolatry, .blasphemy, .murder, .forbiddenRelations, .theft, .limbFromLivingAnimal, .courtsOfJustice]

/-- Whether a Noahide law is a positive obligation (`Dinim`) vs. a prohibition. -/
def isPositiveNoahideLaw : NoahideLaw → Bool
  | .courtsOfJustice => true
  | _ => false

/-- Category of transgression threatened under mortal coercion (Sanhedrin 74a, Yoma 85b). -/
inductive CoercedTransgression where
  | idolatry
  | forbiddenRelations   -- Gilui arayot
  | murder               -- Shefichut damim
  | shabbatDesecration
  | eatingNonKosher
  | otherTorahProhibition
  | rabbinicCustom
  deriving DecidableEq, Repr, Inhabited

/-- Context of mortal coercion (`Ones` / `Pikuach Nefesh`, Sanhedrin 74a). -/
structure CoercionContext where
  isPublicTenJews : Bool          -- Befarhesya (>= 10 Jews present)
  isEraOfPersecutionShmad : Bool  -- Sha'at hashmad (decree against Jewish observance)
  coercerPersonalBenefit : Bool   -- Hana'at atzman (e.g. coercer wants food cooked for himself, not apostasy)
  deriving DecidableEq, Repr, Inhabited

inductive PikuachNefeshVerdict where
  | violateAndLive            -- Ya'avor ve'al yehareg (Vechai bahem, Yoma 85b)
  | giveLifeMartyrdom         -- Yehareg ve'al ya'avor (Sanhedrin 74a)
  deriving DecidableEq, Repr, Inhabited

/-- Exact Talmudic decision procedure for `Pikuach Nefesh` vs. `Yehareg ve'al Ya'avor` (Sanhedrin 74a):
- The 3 cardinal sins (`idolatry`, `forbiddenRelations`, `murder`) ALWAYS require martyrdom.
- All other laws are overridden by saving a life (`violateAndLive`), EXCEPT during `sha'at hashmad`
  (religious persecution) or in public (`befarhesya`) when the coercer aims at religious defiance
  rather than personal benefit (`hana'at atzman`). -/
def evaluatePikuachNefesh (t : CoercedTransgression) (ctx : CoercionContext) : PikuachNefeshVerdict :=
  match t with
  | .idolatry | .forbiddenRelations | .murder => .giveLifeMartyrdom
  | _ =>
    if ctx.isEraOfPersecutionShmad then
      .giveLifeMartyrdom
    else if ctx.isPublicTenJews && !ctx.coercerPersonalBenefit then
      .giveLifeMartyrdom
    else
      .violateAndLive

/-- Speech ethics (`Lashon Hara` and `Motzi Shem Ra`, Arakhin 15b, Pesachim 118a). -/
structure SpeechCase where
  isDerogatoryOrHarmful : Bool
  isFactuallyTrue : Bool
  necessaryForConstructivePurposeToeles : Bool
  verifiedAndNotExaggerated : Bool
  deriving DecidableEq, Repr, Inhabited

inductive SpeechVerdict where
  | permitted
  | prohibitedLashonHara   -- True derogatory speech without constructive necessity
  | prohibitedMotziShemRa  -- False derogatory speech (slander)
  deriving DecidableEq, Repr, Inhabited

def evaluateSpeech (c : SpeechCase) : SpeechVerdict :=
  if !c.isDerogatoryOrHarmful then
    .permitted
  else if !c.isFactuallyTrue then
    .prohibitedMotziShemRa
  else if c.necessaryForConstructivePurposeToeles && c.verifiedAndNotExaggerated then
    .permitted
  else
    .prohibitedLashonHara

/-- `Lifnei Iver` (placing a stumbling block before the blind, Avodah Zarah 6b: `trei ivrei denahara`). -/
inductive EnablingVerdict where
  | permitted
  | prohibitedRabbinicMesayea  -- Assisting when the transgressor could obtain it independently (`chad ivra`)
  | prohibitedTorahLifneiIver  -- Enabling an otherwise impossible transgression (`trei ivrei denahara`)
  deriving DecidableEq, Repr, Inhabited

def evaluateLifneiIver (actIsForbiddenToRecipient : Bool) (recipientCanObtainIndependently : Bool) : EnablingVerdict :=
  if !actIsForbiddenToRecipient then
    .permitted
  else if recipientCanObtainIndependently then
    .prohibitedRabbinicMesayea
  else
    .prohibitedTorahLifneiIver

/-- Honoring parents (`Kibbud Av va'Em`, Leviticus 19:3, Bava Metzia 32a, SA YD 240:15):
One must obey a parent EXCEPT when the parent commands violating a Torah commandment. -/
def mustObeyParentCommand (commandViolatesTorahLaw : Bool) : Bool :=
  !commandViolatesTorahLaw

/-- Charity (`Tzedakah` & `Ma'aser Kesafim`, Ketubot 50a, SA YD 249:1):
10% is standard (`ma'aser`), up to 20% is optimal (`chomesh`), and giving >20% is generally discouraged (`al yevazbez yoter mechomesh`) unless for immediate life-saving. -/
inductive TzedakahAssessment where
  | belowMaaser
  | standardMaaser      -- 10% to 19%
  | optimalChomesh      -- 20%
  | excessiveAbove20Pct -- >20% (discouraged lest one become dependent, except pikuach nefesh)
  deriving DecidableEq, Repr, Inhabited

def evaluateTzedakahPercent (percentOfNetIncome : Nat) (isPikuachNefeshEmergency : Bool) : TzedakahAssessment :=
  if percentOfNetIncome < 10 then
    .belowMaaser
  else if percentOfNetIncome < 20 then
    .standardMaaser
  else if percentOfNetIncome == 20 || isPikuachNefeshEmergency then
    .optimalChomesh
  else
    .excessiveAbove20Pct

/-- Mourning (`Avelut`, Moed Katan 19a–20b, SA YD 374, 399):
Mandatory for the 7 close relatives (parent, spouse, child, sibling).
Shiva = 7 days; Shloshim = 30 days; Parent = 12 months. A major pilgrimage festival cancels remaining Shiva once begun. -/
inductive DeceasedRelative where
  | fatherOrMother
  | spouseChildOrSibling
  | otherRelative
  deriving DecidableEq, Repr, Inhabited

def requiredMourningDays (rel : DeceasedRelative) : Nat :=
  match rel with
  | .fatherOrMother => 365
  | .spouseChildOrSibling => 30
  | .otherRelative => 0

def shivaCancelledByFestival (shivaAlreadyStartedBeforeFestival : Bool) (isMajorFestival : Bool) : Bool :=
  shivaAlreadyStartedBeforeFestival && isMajorFestival

/-- Forbidden fiber mixture (`Sha'atnez`, Deuteronomy 22:11, Kilayim 9:1, SA YD 298):
ONLY sheep wool combined with linen (flax) is prohibited as Sha'atnez. -/
inductive FabricFiber where
  | sheepWool
  | linenFlax
  | cotton
  | silk
  | synthetic
  deriving DecidableEq, Repr, Inhabited

def isShatnez (f1 f2 : FabricFiber) : Bool :=
  (f1 == .sheepWool && f2 == .linenFlax) || (f1 == .linenFlax && f2 == .sheepWool)

/-- Halakhic conversion (`Geirut`, Yevamot 47a–b, SA YD 268):
Requires sincere acceptance of mitzvot (`kabbalat mitzvot`), circumcision (`milah`) if male, immersion (`tevilah`) in a valid mikveh, before a Beit Din of 3 qualified judges. -/
structure ConversionCase where
  acceptedMitzvot : Bool
  isMale : Bool
  hadCircumcisionOrHatafatDam : Bool
  immersedInValidMikveh : Bool
  beitDinCount : Nat
  deriving DecidableEq, Repr, Inhabited

def conversionValid (c : ConversionCase) : Bool :=
  c.acceptedMitzvot &&
  ((!c.isMale) || c.hadCircumcisionOrHatafatDam) &&
  c.immersedInValidMikveh &&
  c.beitDinCount >= 3

/-- Wasteful destruction (`Bal Tashchit`, Deuteronomy 20:19, Bava Kamma 91b, Shabbat 129a):
Permitted ONLY when serving a constructive human medical, economic, or greater benefit. -/
def destructionPermittedUnderBalTashchit (forConstructiveHumanNeed : Bool) : Bool :=
  forConstructiveHumanNeed

/-- Animal cruelty (`Tza'ar Ba'alei Chaim`, Bava Metzia 32b, Rema EH 5:14):
Permitted ONLY for genuine human medical or legitimate livelihood need. -/
def animalDiscomfortPermitted (forHumanMedicalOrLivelihoodNeed : Bool) : Bool :=
  forHumanMedicalOrLivelihoodNeed

/-- Kohen corpse-impurity prohibition (`Tumat Kohanim`, Leviticus 21:1–4, Yevamot 22b, SA YD 369–373):
A Kohen may become impure ONLY for the 7 immediate relatives (father, mother, wife, son, daughter, brother, unmarried sister) OR an unattended corpse (`met mitzvah`),
NOT for a brother-in-law, grandparent, cousin, or friend. -/
inductive KohenDeceasedRelation where
  | fatherOrMother
  | wife
  | sonOrDaughter
  | brotherOrUnmarriedSister
  | metMitzvahUnattendedCorpse
  | marriedSister
  | brotherInLawOrOtherRelative
  | nonRelativeFriend
  deriving DecidableEq, Repr, Inhabited

def kohenMayDefileForDeceased (isKohenGadol : Bool) (rel : KohenDeceasedRelation) : Bool :=
  match rel with
  | .metMitzvahUnattendedCorpse => true
  | .fatherOrMother | .wife | .sonOrDaughter | .brotherOrUnmarriedSister => !isKohenGadol
  | .marriedSister | .brotherInLawOrOtherRelative | .nonRelativeFriend => false

/-- Circumcision (`Brit Milah`) overriding Shabbat (Shabbat 132a–135b, SA YD 266):
Overrides Shabbat ONLY on the exact 8th day for a healthy baby born via natural vaginal delivery (not delayed milah, not C-section, not twilight doubt). -/
def britMilahOverridesShabbat
    (isExactEighthDay : Bool)
    (babyHealthy : Bool)
    (naturalVaginalDelivery : Bool)
    (clearDayNotBeinHashmashotDoubt : Bool) : Bool :=
  isExactEighthDay && babyHealthy && naturalVaginalDelivery && clearDayNotBeinHashmashotDoubt

/-- Redemption of the firstborn son (`Pidyon HaBen`, Numbers 18:15–16, Bekhorot 46a–49a, SA YD 305):
Required on Day 31 ONLY if firstborn male opening the mother's womb (`peter rechem`), natural birth (not C-section), no prior miscarriage/birth, and neither parent is Kohen or Levi. -/
def pidyonHaBenRequired
    (isMale : Bool)
    (mothersFirstOpeningOfWomb : Bool)
    (naturalBirthNotCSection : Bool)
    (neitherParentKohenOrLevi : Bool) : Bool :=
  isMale && mothersFirstOpeningOfWomb && naturalBirthNotCSection && neitherParentKohenOrLevi

/-- Shaving the beard (`Lo Tashchit`, Leviticus 19:27, Makkot 20a–21a, SA YD 181) and permanent tattoos (`Ketovet Ka'aka`, Leviticus 19:28, SA YD 180). -/
inductive ShavingTool where
  | straightRazorBlade
  | scissorsOrLiftAndCutNonRazorElectric
  | depilatoryCream
  deriving DecidableEq, Repr, Inhabited

def shavingBeardCornersPermitted (tool : ShavingTool) : Bool :=
  match tool with
  | .straightRazorBlade => false
  | .scissorsOrLiftAndCutNonRazorElectric | .depilatoryCream => true

def permanentInkTattooPermitted (forMedicalSurgicalMarkingOnly : Bool) : Bool :=
  forMedicalSurgicalMarkingOnly

/-- Honoring Torah scholars and elders (`Mipnei Seivah Takum`, Leviticus 19:32, Kiddushin 32b–33a, SA YD 244):
Requires standing when a Torah sage or elder (age >= 70) enters within 4 amot. -/
def mustRiseForElderOrSage (isTorahSage : Bool) (ageYears : Nat) (withinFourAmot : Bool) : Bool :=
  withinFourAmot && (isTorahSage || ageYears >= 70)

/-- Prohibition of deception (`Genivat Da'at`, Chullin 94a, SA CM 228:6) and duty to rescue (`Lo Ta'amod al Dam Re'echa`, Sanhedrin 73a). -/
def genivatDaatPermitted (createsFalseImpressionForUnmeritedGratitudeOrGain : Bool) : Bool :=
  !createsFalseImpressionForUnmeritedGratitudeOrGain

end Talmud.Semantics.EthicsAndNoahide
