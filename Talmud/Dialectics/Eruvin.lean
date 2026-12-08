import Talmud.Kernel.Dialectics
import Talmud.Bavli.Eruvin

/-! # Dialectical audit of Eruvin -/

namespace Talmud.Dialectics.Eruvin

def summary : DialecticsSummary :=
  { tractate := .eruvin
  , mishnah := 94
  , gemara := 85
  , beraita := 86
  , kushya := 176
  , terutz := 87
  , teyuvta := 16
  , teiku := 3
  , machloket := 101
  , halakha := 87
  , prooftext := 135 }

def teikuHits : List MoveHit :=
  [⟨91, 10, .teiku⟩, ⟨178, 7, .teiku⟩, ⟨196, 9, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨4, 2, .teyuvta⟩, ⟨18, 9, .teyuvta⟩, ⟨30, 7, .teyuvta⟩, ⟨31, 6, .teyuvta⟩, ⟨31, 7, .teyuvta⟩, ⟨38, 6, .teyuvta⟩, ⟨56, 6, .teyuvta⟩, ⟨58, 8, .teyuvta⟩, ⟨112, 15, .teyuvta⟩, ⟨113, 5, .teyuvta⟩, ⟨133, 9, .teyuvta⟩, ⟨133, 10, .teyuvta⟩, ⟨133, 18, .teyuvta⟩, ⟨143, 2, .teyuvta⟩, ⟨143, 3, .teyuvta⟩, ⟨163, 2, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .eruvin Talmud.Bavli.Eruvin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .eruvin Talmud.Bavli.Eruvin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Eruvin
