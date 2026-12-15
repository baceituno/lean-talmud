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

end Talmud.Semantics.BerachotAndTefillah
