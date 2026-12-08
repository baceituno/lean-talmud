import Talmud.Kernel.Dialectics
import Talmud.Bavli.Makkot

/-! # Dialectical audit of Makkot -/

namespace Talmud.Dialectics.Makkot

def summary : DialecticsSummary :=
  { tractate := .makkot
  , mishnah := 32
  , gemara := 30
  , beraita := 34
  , kushya := 55
  , terutz := 24
  , teyuvta := 0
  , teiku := 2
  , machloket := 18
  , halakha := 4
  , prooftext := 106 }

def teikuHits : List MoveHit :=
  [⟨12, 9, .teiku⟩, ⟨37, 14, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  []

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .makkot Talmud.Bavli.Makkot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .makkot Talmud.Bavli.Makkot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Makkot
