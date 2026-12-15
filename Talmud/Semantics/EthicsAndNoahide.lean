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

end Talmud.Semantics.EthicsAndNoahide
