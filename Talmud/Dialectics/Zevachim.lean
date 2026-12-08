import Talmud.Kernel.Dialectics
import Talmud.Bavli.Zevachim

/-! # Dialectical audit of Zevachim -/

namespace Talmud.Dialectics.Zevachim

def summary : DialecticsSummary :=
  { tractate := .zevachim
  , mishnah := 90
  , gemara := 70
  , beraita := 119
  , kushya := 121
  , terutz := 36
  , teyuvta := 8
  , teiku := 17
  , machloket := 84
  , halakha := 13
  , prooftext := 375 }

def teikuHits : List MoveHit :=
  [⟨7, 18, .teiku⟩, ⟨17, 24, .teiku⟩, ⟨32, 1, .teiku⟩, ⟨46, 9, .teiku⟩, ⟨99, 5, .teiku⟩, ⟨99, 7, .teiku⟩, ⟨164, 2, .teiku⟩, ⟨174, 4, .teiku⟩, ⟨195, 4, .teiku⟩, ⟨203, 8, .teiku⟩, ⟨208, 1, .teiku⟩, ⟨208, 2, .teiku⟩, ⟨214, 4, .teiku⟩, ⟨218, 27, .teiku⟩, ⟨235, 5, .teiku⟩, ⟨238, 5, .teiku⟩, ⟨238, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨27, 1, .teyuvta⟩, ⟨28, 9, .teyuvta⟩, ⟨67, 1, .teyuvta⟩, ⟨71, 7, .teyuvta⟩, ⟨168, 3, .teyuvta⟩, ⟨189, 11, .teyuvta⟩, ⟨220, 15, .teyuvta⟩, ⟨237, 12, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .zevachim Talmud.Bavli.Zevachim.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .zevachim Talmud.Bavli.Zevachim.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Zevachim
