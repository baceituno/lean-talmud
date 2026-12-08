/-!
# Core coordinates of the Babylonian Talmud, Mishnah, and Tanakh

Every tractate of the Babylonian Talmud (37), every tractate of the Mishnah (63), and every book
of Tanakh (39) is represented as a finite decidable type. Coordinates (`BavliLoc`, `MishnahLoc`,
`TanakhLoc`) carry no prose strings, so structural and citation checks reduce directly in Lean's
kernel.
-/

namespace Talmud

inductive Seder where
  | zeraim
  | moed
  | nashim
  | nezikin
  | kodashim
  | tahorot
  deriving DecidableEq, Repr, Inhabited

/-- The 37 tractates of the Babylonian Talmud (Vilna Shas order). -/
inductive Tractate where
  -- Seder Zeraim (1)
  | berakhot
  -- Seder Moed (11)
  | shabbat | eruvin | pesachim | roshHashanah | yoma | sukkah
  | beitzah | taanit | megillah | moedKatan | chagigah
  -- Seder Nashim (7)
  | yevamot | ketubot | nedarim | nazir | sotah | gittin | kiddushin
  -- Seder Nezikin (8)
  | bavaKamma | bavaMetzia | bavaBatra | sanhedrin | makkot
  | shevuot | avodahZarah | horayot
  -- Seder Kodashim (9)
  | zevachim | menachot | chullin | bekhorot | arakhin
  | temurah | keritot | meilah | tamid
  -- Seder Tahorot (1)
  | niddah
  deriving DecidableEq, Repr, Inhabited

def Tractate.seder : Tractate → Seder
  | .berakhot => .zeraim
  | .shabbat | .eruvin | .pesachim | .roshHashanah | .yoma | .sukkah
  | .beitzah | .taanit | .megillah | .moedKatan | .chagigah => .moed
  | .yevamot | .ketubot | .nedarim | .nazir | .sotah | .gittin | .kiddushin => .nashim
  | .bavaKamma | .bavaMetzia | .bavaBatra | .sanhedrin | .makkot
  | .shevuot | .avodahZarah | .horayot => .nezikin
  | .zevachim | .menachot | .chullin | .bekhorot | .arakhin
  | .temurah | .keritot | .meilah | .tamid => .kodashim
  | .niddah => .tahorot

def allTractates : List Tractate :=
  [ .berakhot
  , .shabbat, .eruvin, .pesachim, .roshHashanah, .yoma, .sukkah
  , .beitzah, .taanit, .megillah, .moedKatan, .chagigah
  , .yevamot, .ketubot, .nedarim, .nazir, .sotah, .gittin, .kiddushin
  , .bavaKamma, .bavaMetzia, .bavaBatra, .sanhedrin, .makkot
  , .shevuot, .avodahZarah, .horayot
  , .zevachim, .menachot, .chullin, .bekhorot, .arakhin
  , .temurah, .keritot, .meilah, .tamid
  , .niddah ]

theorem mem_allTractates (t : Tractate) : t ∈ allTractates := by
  cases t <;> decide

theorem allTractates_length : allTractates.length = 37 := by decide

/-- All 63 tractates of the Mishnah. -/
inductive MishnahTractate where
  -- Zeraim (11)
  | berakhot | peah | demai | kilayim | sheviit | terumot
  | maasrot | maaserSheni | challah | orlah | bikkurim
  -- Moed (12)
  | shabbat | eruvin | pesachim | shekalim | yoma | sukkah
  | beitzah | roshHashanah | taanit | megillah | moedKatan | chagigah
  -- Nashim (7)
  | yevamot | ketubot | nedarim | nazir | sotah | gittin | kiddushin
  -- Nezikin (10)
  | bavaKamma | bavaMetzia | bavaBatra | sanhedrin | makkot
  | shevuot | eduyot | avodahZarah | avot | horayot
  -- Kodashim (11)
  | zevachim | menachot | chullin | bekhorot | arakhin
  | temurah | keritot | meilah | tamid | middot | kinnim
  -- Tahorot (12)
  | kelim | oholot | negaim | parah | tahorot | mikvaot
  | niddah | makhshirin | zavim | tevulYom | yadayim | oktzin
  deriving DecidableEq, Repr, Inhabited

def allMishnahTractates : List MishnahTractate :=
  [ .berakhot, .peah, .demai, .kilayim, .sheviit, .terumot
  , .maasrot, .maaserSheni, .challah, .orlah, .bikkurim
  , .shabbat, .eruvin, .pesachim, .shekalim, .yoma, .sukkah
  , .beitzah, .roshHashanah, .taanit, .megillah, .moedKatan, .chagigah
  , .yevamot, .ketubot, .nedarim, .nazir, .sotah, .gittin, .kiddushin
  , .bavaKamma, .bavaMetzia, .bavaBatra, .sanhedrin, .makkot
  , .shevuot, .eduyot, .avodahZarah, .avot, .horayot
  , .zevachim, .menachot, .chullin, .bekhorot, .arakhin
  , .temurah, .keritot, .meilah, .tamid, .middot, .kinnim
  , .kelim, .oholot, .negaim, .parah, .tahorot, .mikvaot
  , .niddah, .makhshirin, .zavim, .tevulYom, .yadayim, .oktzin ]

theorem mem_allMishnahTractates (m : MishnahTractate) : m ∈ allMishnahTractates := by
  cases m <;> decide

theorem allMishnahTractates_length : allMishnahTractates.length = 63 := by decide

/-- All 39 books of Tanakh. -/
inductive TanakhBook where
  -- Torah (5)
  | genesis | exodus | leviticus | numbers | deuteronomy
  -- Prophets (21)
  | joshua | judges | iSamuel | iiSamuel | iKings | iiKings
  | isaiah | jeremiah | ezekiel
  | hosea | joel | amos | obadiah | jonah | micah
  | nahum | habakkuk | zephaniah | haggai | zechariah | malachi
  -- Writings (13)
  | psalms | proverbs | job | songOfSongs | ruth | lamentations
  | ecclesiastes | esther | daniel | ezra | nehemiah
  | iChronicles | iiChronicles
  deriving DecidableEq, Repr, Inhabited

def allTanakhBooks : List TanakhBook :=
  [ .genesis, .exodus, .leviticus, .numbers, .deuteronomy
  , .joshua, .judges, .iSamuel, .iiSamuel, .iKings, .iiKings
  , .isaiah, .jeremiah, .ezekiel
  , .hosea, .joel, .amos, .obadiah, .jonah, .micah
  , .nahum, .habakkuk, .zephaniah, .haggai, .zechariah, .malachi
  , .psalms, .proverbs, .job, .songOfSongs, .ruth, .lamentations
  , .ecclesiastes, .esther, .daniel, .ezra, .nehemiah
  , .iChronicles, .iiChronicles ]

theorem mem_allTanakhBooks (b : TanakhBook) : b ∈ allTanakhBooks := by
  cases b <;> decide

theorem allTanakhBooks_length : allTanakhBooks.length = 39 := by decide

/-- Side of a Talmud folio (amud alef or amud bet). -/
inductive Amud where
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

/-- Folio coordinate (e.g. 2a maps to amudIdx 2, 2b to 3, 25b to 49). -/
def dafToIdx (daf : Nat) (amud : Amud) : Nat :=
  (daf - 1) * 2 + match amud with | .a => 0 | .b => 1

def idxToDaf (idx : Nat) : Nat × Amud :=
  (idx / 2 + 1, if idx % 2 == 0 then .a else .b)

theorem dafIdx_2a : dafToIdx 2 .a = 2 := by decide
theorem dafIdx_2b : dafToIdx 2 .b = 3 := by decide
theorem dafIdx_tamid_25b : dafToIdx 25 .b = 49 := by decide
theorem dafIdx_nazir_33b : dafToIdx 33 .b = 65 := by decide

/-- Exact coordinate inside the Babylonian Talmud (1-based segment index on an amud). -/
structure BavliLoc where
  tractate : Tractate
  amudIdx : Nat
  seg : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact coordinate inside the Mishnah (1-based chapter and mishnah). -/
structure MishnahLoc where
  tractate : MishnahTractate
  chapter : Nat
  mishnah : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact coordinate inside Tanakh (1-based chapter and verse). -/
structure TanakhLoc where
  book : TanakhBook
  chapter : Nat
  verse : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Target of a verified cross-reference from the Babylonian Talmud. -/
inductive RefTarget where
  | bavli (loc : BavliLoc)
  | mishnah (loc : MishnahLoc)
  | tanakh (loc : TanakhLoc)
  deriving DecidableEq, Repr, Inhabited

end Talmud
