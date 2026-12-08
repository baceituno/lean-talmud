import Talmud.Kernel.Dialectics
import Talmud.Bavli.Sanhedrin

/-! # Dialectical audit of Sanhedrin -/

namespace Talmud.Dialectics.Sanhedrin

def summary : DialecticsSummary :=
  { tractate := .sanhedrin
  , mishnah := 80
  , gemara := 68
  , beraita := 226
  , kushya := 111
  , terutz := 41
  , teyuvta := 4
  , teiku := 5
  , machloket := 67
  , halakha := 40
  , prooftext := 775 }

def teikuHits : List MoveHit :=
  [⟨21, 6, .teiku⟩, ⟨169, 21, .teiku⟩, ⟨189, 6, .teiku⟩, ⟨222, 15, .teiku⟩, ⟨222, 17, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨52, 13, .teyuvta⟩, ⟨61, 4, .teyuvta⟩, ⟨164, 5, .teyuvta⟩, ⟨175, 2, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .sanhedrin Talmud.Bavli.Sanhedrin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .sanhedrin Talmud.Bavli.Sanhedrin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Sanhedrin
