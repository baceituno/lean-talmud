import Talmud.Kernel.Dialectics
import Talmud.Bavli.Tamid

/-! # Dialectical audit of Tamid -/

namespace Talmud.Dialectics.Tamid

def summary : DialecticsSummary :=
  { tractate := .tamid
  , mishnah := 31
  , gemara := 4
  , beraita := 3
  , kushya := 7
  , terutz := 1
  , teyuvta := 0
  , teiku := 0
  , machloket := 0
  , halakha := 0
  , prooftext := 15 }

def teikuHits : List MoveHit :=
  []

def teyuvtaHits : List MoveHit :=
  []

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .tamid Talmud.Bavli.Tamid.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .tamid Talmud.Bavli.Tamid.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Tamid
