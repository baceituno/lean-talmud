import Talmud.Kernel.Dialectics
import Talmud.Bavli.Chagigah

/-! # Dialectical audit of Chagigah -/

namespace Talmud.Dialectics.Chagigah

def summary : DialecticsSummary :=
  { tractate := .chagigah
  , mishnah := 19
  , gemara := 16
  , beraita := 38
  , kushya := 45
  , terutz := 22
  , teyuvta := 0
  , teiku := 2
  , machloket := 12
  , halakha := 3
  , prooftext := 125 }

def teikuHits : List MoveHit :=
  [⟨6, 2, .teiku⟩, ⟨11, 14, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  []

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .chagigah Talmud.Bavli.Chagigah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .chagigah Talmud.Bavli.Chagigah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Chagigah
