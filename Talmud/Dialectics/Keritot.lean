import Talmud.Kernel.Dialectics
import Talmud.Bavli.Keritot

/-! # Dialectical audit of Keritot -/

namespace Talmud.Dialectics.Keritot

def summary : DialecticsSummary :=
  { tractate := .keritot
  , mishnah := 41
  , gemara := 32
  , beraita := 55
  , kushya := 54
  , terutz := 13
  , teyuvta := 3
  , teiku := 0
  , machloket := 26
  , halakha := 5
  , prooftext := 103 }

def teikuHits : List MoveHit :=
  []

def teyuvtaHits : List MoveHit :=
  [⟨24, 10, .teyuvta⟩, ⟨42, 11, .teyuvta⟩, ⟨54, 23, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .keritot Talmud.Bavli.Keritot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .keritot Talmud.Bavli.Keritot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Keritot
