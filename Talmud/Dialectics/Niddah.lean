import Talmud.Kernel.Dialectics
import Talmud.Bavli.Niddah

/-! # Dialectical audit of Niddah -/

namespace Talmud.Dialectics.Niddah

def summary : DialecticsSummary :=
  { tractate := .niddah
  , mishnah := 72
  , gemara := 65
  , beraita := 125
  , kushya := 95
  , terutz := 34
  , teyuvta := 13
  , teiku := 9
  , machloket := 59
  , halakha := 54
  , prooftext := 140 }

def teikuHits : List MoveHit :=
  [⟨37, 16, .teiku⟩, ⟨38, 25, .teiku⟩, ⟨43, 7, .teiku⟩, ⟨48, 8, .teiku⟩, ⟨67, 5, .teiku⟩, ⟨84, 17, .teiku⟩, ⟨84, 19, .teiku⟩, ⟨85, 2, .teiku⟩, ⟨124, 11, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨35, 5, .teyuvta⟩, ⟨35, 6, .teyuvta⟩, ⟨52, 1, .teyuvta⟩, ⟨56, 25, .teyuvta⟩, ⟨57, 6, .teyuvta⟩, ⟨73, 14, .teyuvta⟩, ⟨73, 18, .teyuvta⟩, ⟨76, 12, .teyuvta⟩, ⟨90, 3, .teyuvta⟩, ⟨126, 7, .teyuvta⟩, ⟨135, 2, .teyuvta⟩, ⟨135, 3, .teyuvta⟩, ⟨135, 6, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .niddah Talmud.Bavli.Niddah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .niddah Talmud.Bavli.Niddah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Niddah
