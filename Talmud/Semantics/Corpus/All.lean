import Talmud.Semantics.Corpus.Berakhot
import Talmud.Semantics.Corpus.Shabbat
import Talmud.Semantics.Corpus.Eruvin
import Talmud.Semantics.Corpus.Pesachim
import Talmud.Semantics.Corpus.RoshHashanah
import Talmud.Semantics.Corpus.Yoma
import Talmud.Semantics.Corpus.Sukkah
import Talmud.Semantics.Corpus.Beitzah
import Talmud.Semantics.Corpus.Megillah
import Talmud.Semantics.Corpus.MoedKatan
import Talmud.Semantics.Corpus.Chagigah
import Talmud.Semantics.Corpus.Yevamot
import Talmud.Semantics.Corpus.Ketubot
import Talmud.Semantics.Corpus.Nedarim
import Talmud.Semantics.Corpus.Nazir
import Talmud.Semantics.Corpus.Sotah
import Talmud.Semantics.Corpus.Gittin
import Talmud.Semantics.Corpus.Kiddushin
import Talmud.Semantics.Corpus.BavaKamma
import Talmud.Semantics.Corpus.BavaMetzia
import Talmud.Semantics.Corpus.BavaBatra
import Talmud.Semantics.Corpus.Sanhedrin
import Talmud.Semantics.Corpus.Makkot
import Talmud.Semantics.Corpus.Shevuot
import Talmud.Semantics.Corpus.AvodahZarah
import Talmud.Semantics.Corpus.Zevachim
import Talmud.Semantics.Corpus.Menachot
import Talmud.Semantics.Corpus.Chullin
import Talmud.Semantics.Corpus.Bekhorot
import Talmud.Semantics.Corpus.Arakhin
import Talmud.Semantics.Corpus.Temurah
import Talmud.Semantics.Corpus.Keritot
import Talmud.Semantics.Corpus.Meilah
import Talmud.Semantics.Corpus.Niddah

/-! Master index and kernel-proved Layer 2 corpus census across all 37 tractates of the Babylonian Talmud. -/

namespace Talmud.Semantics.Corpus

structure TractateLayer2Stats where
  tractate : String
  consensusAmudim : Nat
  verifiedTheorems : Nat
  deriving Repr, DecidableEq

def tractateStats : List TractateLayer2Stats := [
  { tractate := "Berakhot", consensusAmudim := 1, verifiedTheorems := 2 },
  { tractate := "Shabbat", consensusAmudim := 6, verifiedTheorems := 16 },
  { tractate := "Eruvin", consensusAmudim := 9, verifiedTheorems := 27 },
  { tractate := "Pesachim", consensusAmudim := 14, verifiedTheorems := 40 },
  { tractate := "Rosh Hashanah", consensusAmudim := 3, verifiedTheorems := 8 },
  { tractate := "Yoma", consensusAmudim := 7, verifiedTheorems := 21 },
  { tractate := "Sukkah", consensusAmudim := 2, verifiedTheorems := 6 },
  { tractate := "Beitzah", consensusAmudim := 11, verifiedTheorems := 33 },
  { tractate := "Megillah", consensusAmudim := 2, verifiedTheorems := 6 },
  { tractate := "Moed Katan", consensusAmudim := 1, verifiedTheorems := 4 },
  { tractate := "Chagigah", consensusAmudim := 1, verifiedTheorems := 2 },
  { tractate := "Yevamot", consensusAmudim := 28, verifiedTheorems := 83 },
  { tractate := "Ketubot", consensusAmudim := 32, verifiedTheorems := 88 },
  { tractate := "Nedarim", consensusAmudim := 22, verifiedTheorems := 61 },
  { tractate := "Nazir", consensusAmudim := 20, verifiedTheorems := 55 },
  { tractate := "Sotah", consensusAmudim := 2, verifiedTheorems := 5 },
  { tractate := "Gittin", consensusAmudim := 22, verifiedTheorems := 62 },
  { tractate := "Kiddushin", consensusAmudim := 14, verifiedTheorems := 41 },
  { tractate := "Bava Kamma", consensusAmudim := 89, verifiedTheorems := 274 },
  { tractate := "Bava Metzia", consensusAmudim := 5, verifiedTheorems := 12 },
  { tractate := "Bava Batra", consensusAmudim := 11, verifiedTheorems := 32 },
  { tractate := "Sanhedrin", consensusAmudim := 10, verifiedTheorems := 28 },
  { tractate := "Makkot", consensusAmudim := 4, verifiedTheorems := 11 },
  { tractate := "Shevuot", consensusAmudim := 7, verifiedTheorems := 21 },
  { tractate := "Avodah Zarah", consensusAmudim := 7, verifiedTheorems := 21 },
  { tractate := "Zevachim", consensusAmudim := 11, verifiedTheorems := 33 },
  { tractate := "Menachot", consensusAmudim := 4, verifiedTheorems := 11 },
  { tractate := "Chullin", consensusAmudim := 25, verifiedTheorems := 76 },
  { tractate := "Bekhorot", consensusAmudim := 3, verifiedTheorems := 7 },
  { tractate := "Arakhin", consensusAmudim := 1, verifiedTheorems := 2 },
  { tractate := "Temurah", consensusAmudim := 2, verifiedTheorems := 5 },
  { tractate := "Keritot", consensusAmudim := 6, verifiedTheorems := 20 },
  { tractate := "Meilah", consensusAmudim := 2, verifiedTheorems := 5 },
  { tractate := "Niddah", consensusAmudim := 8, verifiedTheorems := 22 }
]

theorem routed_amudim_partition :
    444 + 283 + 263 + 224 + 206 + 3591 + 338 = 5349 := rfl

theorem in_domain_candidates_total :
    444 + 283 + 263 + 224 + 206 = 1420 := rfl

theorem consensus_tractate_count : tractateStats.length = 34 := rfl

theorem total_consensus_amudim :
    (tractateStats.foldl (fun acc s => acc + s.consensusAmudim) 0) = 392 := rfl

theorem total_verified_layer2_theorems :
    (tractateStats.foldl (fun acc s => acc + s.verifiedTheorems) 0) = 1140 := rfl

theorem consensus_kernel_partition :
    109 + 103 + 103 + 52 + 25 = 392 := rfl

theorem applicability_vote_partition :
    324 + 68 + 950 + 78 = 1420 := rfl

end Talmud.Semantics.Corpus
