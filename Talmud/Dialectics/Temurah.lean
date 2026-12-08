import Talmud.Kernel.Dialectics
import Talmud.Bavli.Temurah

/-! # Dialectical audit of Temurah -/

namespace Talmud.Dialectics.Temurah

def summary : DialecticsSummary :=
  { tractate := .temurah
  , mishnah := 34
  , gemara := 31
  , beraita := 38
  , kushya := 56
  , terutz := 29
  , teyuvta := 26
  , teiku := 13
  , machloket := 23
  , halakha := 3
  , prooftext := 93 }

def teikuHits : List MoveHit :=
  [⟨4, 2, .teiku⟩, ⟨17, 4, .teiku⟩, ⟨17, 10, .teiku⟩, ⟨17, 16, .teiku⟩, ⟨18, 2, .teiku⟩, ⟨21, 11, .teiku⟩, ⟨21, 14, .teiku⟩, ⟨43, 6, .teiku⟩, ⟨43, 7, .teiku⟩, ⟨43, 13, .teiku⟩, ⟨51, 5, .teiku⟩, ⟨52, 14, .teiku⟩, ⟨57, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨8, 1, .teyuvta⟩, ⟨8, 4, .teyuvta⟩, ⟨8, 8, .teyuvta⟩, ⟨8, 11, .teyuvta⟩, ⟨8, 16, .teyuvta⟩, ⟨9, 2, .teyuvta⟩, ⟨9, 5, .teyuvta⟩, ⟨9, 12, .teyuvta⟩, ⟨9, 22, .teyuvta⟩, ⟨10, 1, .teyuvta⟩, ⟨10, 3, .teyuvta⟩, ⟨10, 6, .teyuvta⟩, ⟨10, 10, .teyuvta⟩, ⟨13, 8, .teyuvta⟩, ⟨13, 9, .teyuvta⟩, ⟨13, 11, .teyuvta⟩, ⟨21, 9, .teyuvta⟩, ⟨42, 5, .teyuvta⟩, ⟨45, 4, .teyuvta⟩, ⟨45, 8, .teyuvta⟩, ⟨49, 2, .teyuvta⟩, ⟨57, 22, .teyuvta⟩, ⟨62, 5, .teyuvta⟩, ⟨62, 10, .teyuvta⟩, ⟨64, 11, .teyuvta⟩, ⟨64, 17, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .temurah Talmud.Bavli.Temurah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .temurah Talmud.Bavli.Temurah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Temurah
