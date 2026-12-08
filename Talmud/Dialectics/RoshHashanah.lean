import Talmud.Kernel.Dialectics
import Talmud.Bavli.RoshHashanah

/-! # Dialectical audit of Rosh Hashanah -/

namespace Talmud.Dialectics.RoshHashanah

def summary : DialecticsSummary :=
  { tractate := .roshHashanah
  , mishnah := 34
  , gemara := 29
  , beraita := 69
  , kushya := 38
  , terutz := 20
  , teyuvta := 1
  , teiku := 1
  , machloket := 7
  , halakha := 17
  , prooftext := 147 }

def teikuHits : List MoveHit :=
  [⟨58, 13, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨38, 7, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .roshHashanah Talmud.Bavli.RoshHashanah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .roshHashanah Talmud.Bavli.RoshHashanah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.RoshHashanah
