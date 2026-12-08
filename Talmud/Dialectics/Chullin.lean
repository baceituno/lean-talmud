import Talmud.Kernel.Dialectics
import Talmud.Bavli.Chullin

/-! # Dialectical audit of Chullin -/

namespace Talmud.Dialectics.Chullin

def summary : DialecticsSummary :=
  { tractate := .chullin
  , mishnah := 88
  , gemara := 88
  , beraita := 132
  , kushya := 174
  , terutz := 77
  , teyuvta := 8
  , teiku := 29
  , machloket := 106
  , halakha := 75
  , prooftext := 259 }

def teikuHits : List MoveHit :=
  [⟨32, 13, .teiku⟩, ⟨45, 2, .teiku⟩, ⟨45, 10, .teiku⟩, ⟨59, 9, .teiku⟩, ⟨59, 10, .teiku⟩, ⟨62, 15, .teiku⟩, ⟨72, 1, .teiku⟩, ⟨88, 12, .teiku⟩, ⟨89, 17, .teiku⟩, ⟨90, 10, .teiku⟩, ⟨103, 5, .teiku⟩, ⟨109, 18, .teiku⟩, ⟨111, 11, .teiku⟩, ⟨119, 1, .teiku⟩, ⟨133, 6, .teiku⟩, ⟨133, 7, .teiku⟩, ⟨136, 18, .teiku⟩, ⟨138, 17, .teiku⟩, ⟨148, 7, .teiku⟩, ⟨183, 3, .teiku⟩, ⟨224, 15, .teiku⟩, ⟨242, 18, .teiku⟩, ⟨254, 16, .teiku⟩, ⟨254, 19, .teiku⟩, ⟨255, 1, .teiku⟩, ⟨255, 3, .teiku⟩, ⟨255, 5, .teiku⟩, ⟨279, 4, .teiku⟩, ⟨279, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨8, 14, .teyuvta⟩, ⟨54, 13, .teyuvta⟩, ⟨61, 11, .teyuvta⟩, ⟨85, 15, .teyuvta⟩, ⟨135, 14, .teyuvta⟩, ⟨172, 7, .teyuvta⟩, ⟨261, 15, .teyuvta⟩, ⟨265, 10, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .chullin Talmud.Bavli.Chullin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .chullin Talmud.Bavli.Chullin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Chullin
