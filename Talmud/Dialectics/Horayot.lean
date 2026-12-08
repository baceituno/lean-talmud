import Talmud.Kernel.Dialectics
import Talmud.Bavli.Horayot

/-! # Dialectical audit of Horayot -/

namespace Talmud.Dialectics.Horayot

def summary : DialecticsSummary :=
  { tractate := .horayot
  , mishnah := 19
  , gemara := 19
  , beraita := 31
  , kushya := 13
  , terutz := 6
  , teyuvta := 1
  , teiku := 5
  , machloket := 3
  , halakha := 0
  , prooftext := 84 }

def teikuHits : List MoveHit :=
  [⟨4, 20, .teiku⟩, ⟨5, 1, .teiku⟩, ⟨13, 5, .teiku⟩, ⟨20, 11, .teiku⟩, ⟨26, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨5, 7, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .horayot Talmud.Bavli.Horayot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .horayot Talmud.Bavli.Horayot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Horayot
