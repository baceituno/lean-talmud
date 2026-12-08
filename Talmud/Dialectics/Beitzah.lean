import Talmud.Kernel.Dialectics
import Talmud.Bavli.Beitzah

/-! # Dialectical audit of Beitzah -/

namespace Talmud.Dialectics.Beitzah

def summary : DialecticsSummary :=
  { tractate := .beitzah
  , mishnah := 48
  , gemara := 48
  , beraita := 64
  , kushya := 78
  , terutz := 36
  , teyuvta := 2
  , teiku := 2
  , machloket := 32
  , halakha := 33
  , prooftext := 22 }

def teikuHits : List MoveHit :=
  [⟨27, 10, .teiku⟩, ⟨70, 7, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨34, 12, .teyuvta⟩, ⟨48, 5, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .beitzah Talmud.Bavli.Beitzah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .beitzah Talmud.Bavli.Beitzah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Beitzah
