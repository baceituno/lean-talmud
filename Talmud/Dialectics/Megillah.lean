import Talmud.Kernel.Dialectics
import Talmud.Bavli.Megillah

/-! # Dialectical audit of Megillah -/

namespace Talmud.Dialectics.Megillah

def summary : DialecticsSummary :=
  { tractate := .megillah
  , mishnah := 32
  , gemara := 32
  , beraita := 57
  , kushya := 46
  , terutz := 14
  , teyuvta := 3
  , teiku := 0
  , machloket := 16
  , halakha := 18
  , prooftext := 194 }

def teikuHits : List MoveHit :=
  []

def teyuvtaHits : List MoveHit :=
  [⟨2, 21, .teyuvta⟩, ⟨28, 4, .teyuvta⟩, ⟨38, 8, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .megillah Talmud.Bavli.Megillah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .megillah Talmud.Bavli.Megillah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Megillah
