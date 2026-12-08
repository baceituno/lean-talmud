import Talmud.Kernel.Dialectics
import Talmud.Bavli.Sotah

/-! # Dialectical audit of Sotah -/

namespace Talmud.Dialectics.Sotah

def summary : DialecticsSummary :=
  { tractate := .sotah
  , mishnah := 56
  , gemara := 31
  , beraita := 106
  , kushya := 38
  , terutz := 18
  , teyuvta := 3
  , teiku := 9
  , machloket := 20
  , halakha := 3
  , prooftext := 368 }

def teikuHits : List MoveHit :=
  [⟨6, 13, .teiku⟩, ⟨6, 19, .teiku⟩, ⟨6, 20, .teiku⟩, ⟨7, 1, .teiku⟩, ⟨34, 5, .teiku⟩, ⟨34, 6, .teiku⟩, ⟨34, 7, .teiku⟩, ⟨38, 3, .teiku⟩, ⟨52, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨61, 17, .teyuvta⟩, ⟨71, 3, .teyuvta⟩, ⟨93, 7, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .sotah Talmud.Bavli.Sotah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .sotah Talmud.Bavli.Sotah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Sotah
