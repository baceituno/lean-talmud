import Talmud.Kernel.Dialectics
import Talmud.Bavli.Pesachim

/-! # Dialectical audit of Pesachim -/

namespace Talmud.Dialectics.Pesachim

def summary : DialecticsSummary :=
  { tractate := .pesachim
  , mishnah := 86
  , gemara := 78
  , beraita := 206
  , kushya := 197
  , terutz := 95
  , teyuvta := 15
  , teiku := 7
  , machloket := 79
  , halakha := 40
  , prooftext := 339 }

def teikuHits : List MoveHit :=
  [⟨19, 8, .teiku⟩, ⟨19, 12, .teiku⟩, ⟨89, 16, .teiku⟩, ⟨95, 5, .teiku⟩, ⟨168, 18, .teiku⟩, ⟨171, 5, .teiku⟩, ⟨232, 2, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨51, 7, .teyuvta⟩, ⟨59, 1, .teyuvta⟩, ⟨63, 9, .teyuvta⟩, ⟨73, 5, .teyuvta⟩, ⟨177, 12, .teyuvta⟩, ⟨186, 6, .teyuvta⟩, ⟨186, 7, .teyuvta⟩, ⟨186, 8, .teyuvta⟩, ⟨186, 9, .teyuvta⟩, ⟨186, 10, .teyuvta⟩, ⟨186, 12, .teyuvta⟩, ⟨187, 2, .teyuvta⟩, ⟨192, 2, .teyuvta⟩, ⟨201, 1, .teyuvta⟩, ⟨202, 4, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .pesachim Talmud.Bavli.Pesachim.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .pesachim Talmud.Bavli.Pesachim.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Pesachim
