import Talmud.Kernel.Dialectics
import Talmud.Bavli.Meilah

/-! # Dialectical audit of Meilah -/

namespace Talmud.Dialectics.Meilah

def summary : DialecticsSummary :=
  { tractate := .meilah
  , mishnah := 38
  , gemara := 32
  , beraita := 10
  , kushya := 20
  , terutz := 3
  , teyuvta := 1
  , teiku := 1
  , machloket := 9
  , halakha := 0
  , prooftext := 12 }

def teikuHits : List MoveHit :=
  [⟨5, 7, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨4, 8, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .meilah Talmud.Bavli.Meilah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .meilah Talmud.Bavli.Meilah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Meilah
