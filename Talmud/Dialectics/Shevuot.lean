import Talmud.Kernel.Dialectics
import Talmud.Bavli.Shevuot

/-! # Dialectical audit of Shevuot -/

namespace Talmud.Dialectics.Shevuot

def summary : DialecticsSummary :=
  { tractate := .shevuot
  , mishnah := 55
  , gemara := 21
  , beraita := 43
  , kushya := 48
  , terutz := 13
  , teyuvta := 5
  , teiku := 10
  , machloket := 32
  , halakha := 19
  , prooftext := 124 }

def teikuHits : List MoveHit :=
  [⟨27, 14, .teiku⟩, ⟨27, 17, .teiku⟩, ⟨32, 1, .teiku⟩, ⟨32, 2, .teiku⟩, ⟨32, 3, .teiku⟩, ⟨32, 4, .teiku⟩, ⟨43, 6, .teiku⟩, ⟨43, 7, .teiku⟩, ⟨91, 4, .teiku⟩, ⟨93, 12, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨73, 7, .teyuvta⟩, ⟨77, 15, .teyuvta⟩, ⟨77, 21, .teyuvta⟩, ⟨81, 1, .teyuvta⟩, ⟨81, 4, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .shevuot Talmud.Bavli.Shevuot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .shevuot Talmud.Bavli.Shevuot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Shevuot
