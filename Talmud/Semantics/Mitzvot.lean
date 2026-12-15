import Talmud.Kernel.Basic
import Talmud.Index.Tanakh

/-!
# Semantic Kernel 6: Torah Commandments and the 613 Mitzvot (Taryag)

A closed, decidable model of the 613 Torah commandments (Makkot 23b: 248 positive + 365 negative),
their applicability rules (`mitzvot aseh shehazman grama`, `mitzvot hateluyot ba'aretz`, Temple
and Kohanic scope), penalty hierarchy, and enumeration disputes (Rambam vs. Ramban).
-/

namespace Talmud.Semantics.Mitzvot

/-- Polarity of a Torah commandment (Makkot 23b). -/
inductive MitzvahPolarity where
  | positive   -- Mitzvat Aseh (248)
  | negative   -- Mitzvat Lo Ta'aseh (365)
  deriving DecidableEq, Repr, Inhabited

/-- Primary topical domain of a Torah commandment. -/
inductive MitzvahDomain where
  | beliefAndTorah
  | prayerAndBlessings
  | shabbatAndMoed
  | kashrut
  | familyAndPersonal
  | civilAndTort
  | courtsAndAuthority
  | agriculture
  | templeAndSacrifice
  | purity
  | ethicsAndSpeech
  | kingshipAndWar
  deriving DecidableEq, Repr, Inhabited

/-- Biblical penalty grade for violation (Makkot, Sanhedrin, Keritot). -/
inductive PenaltyGrade where
  | none
  | lashes          -- Malkot (39)
  | deathByHeaven   -- Mitah bidei shamayim
  | karet           -- Excision
  | chenek          -- Strangulation
  | hereg           -- Decapitation
  | sereifah        -- Burning
  | sekilah         -- Stoning
  deriving DecidableEq, Repr, Inhabited

def PenaltyGrade.rank : PenaltyGrade → Nat
  | .none => 0
  | .lashes => 1
  | .deathByHeaven => 2
  | .karet => 3
  | .chenek => 4
  | .hereg => 5
  | .sereifah => 6
  | .sekilah => 7

/-- Canonical counts stated by R. Simlai in Makkot 23b. -/
def positiveMitzvotCount : Nat := 248
def negativeMitzvotCount : Nat := 365
def totalTorahMitzvot : Nat := 613

/-- Applicability flags of a Torah commandment (Kiddushin 29a, 34a–37a). -/
structure MitzvahSpec where
  polarity : MitzvahPolarity
  domain : MitzvahDomain
  timeBound : Bool                -- Mitzvat aseh shehazman grama
  womenExplicitlyIncluded : Bool  -- e.g. Kiddush, Matzah, Hakhel, Simchah
  requiresLandOfIsrael : Bool     -- Mitzvah hateluyah ba'aretz
  requiresTemple : Bool           -- Requires standing Beit HaMikdash
  kohanimOnly : Bool              -- Restricted to Kohanim
  penalty : PenaltyGrade
  deriving DecidableEq, Repr, Inhabited

/-- Subject and historical context for evaluating whether a Torah mitzvah applies. -/
structure ObligationSubject where
  isAdult : Bool
  isWoman : Bool
  isKohen : Bool
  inLandOfIsrael : Bool
  templeStanding : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Whether a Torah commandment obligates `s` under standard Bavli rules (Kiddushin 29a–37b):
- Minors are exempt from Torah obligation.
- Negative commandments bind men and women equally (Kiddushin 29a), except explicit exclusions.
- Time-bound positive commandments exempt women unless explicitly included (`womenExplicitlyIncluded`).
- Land-dependent and Temple-dependent mitzvot require those conditions. -/
def mitzvahObligates (m : MitzvahSpec) (s : ObligationSubject) : Bool :=
  if !s.isAdult then
    false
  else if m.requiresLandOfIsrael && !s.inLandOfIsrael then
    false
  else if m.requiresTemple && !s.templeStanding then
    false
  else if m.kohanimOnly && !s.isKohen then
    false
  else
    match m.polarity with
    | .negative => true
    | .positive =>
      if s.isWoman && m.timeBound && !m.womenExplicitlyIncluded then
        false
      else
        true

/-- Classic Sefer HaMitzvot counting dispute between Rambam and Ramban. -/
inductive EnumerationShitta where
  | rambam   -- Counts belief in God, daily prayer (by Torah), does not count conquering Eretz Yisrael as eternal
  | ramban   -- Counts conquering/dwelling in Eretz Yisrael as eternal positive mitzvah, prayer as rabbinic except in crisis
  deriving DecidableEq, Repr, Inhabited

inductive DisputedMitzvah where
  | beliefInGod
  | dailyPrayerTorah
  | dwellingInIsrael
  | forgettingTorah
  deriving DecidableEq, Repr, Inhabited

def countedIn613 (sh : EnumerationShitta) (d : DisputedMitzvah) : Bool :=
  match sh, d with
  | .rambam, .beliefInGod => true
  | .rambam, .dailyPrayerTorah => true
  | .rambam, .dwellingInIsrael => false
  | .rambam, .forgettingTorah => false
  | .ramban, .beliefInGod => true
  | .ramban, .dailyPrayerTorah => false
  | .ramban, .dwellingInIsrael => true
  | .ramban, .forgettingTorah => true

/-- Whether a cited `TanakhBook`, 1-based `chapter`, and 1-based `verse` is a valid Pentateuch
(Chumash) anchor inside the canonical `Talmud.Index.Tanakh` index. -/
def validPentateuchAnchor (book : TanakhBook) (chapter verse : Nat) : Bool :=
  let isChumash :=
    match book with
    | .genesis | .exodus | .leviticus | .numbers | .deuteronomy => true
    | _ => false
  if !isChumash || chapter == 0 || verse == 0 then
    false
  else
    match (Talmud.Index.Tanakh.chaptersOf book)[chapter - 1]? with
    | some maxVerse => verse <= maxVerse
    | none => false

end Talmud.Semantics.Mitzvot
