import Talmud.Kernel.Dialectics
import Talmud.Bavli.Sukkah

/-! # Dialectical audit of Sukkah -/

namespace Talmud.Dialectics.Sukkah

def summary : DialecticsSummary :=
  { tractate := .sukkah
  , mishnah := 52
  , gemara := 47
  , beraita := 98
  , kushya := 69
  , terutz := 36
  , teyuvta := 13
  , teiku := 3
  , machloket := 60
  , halakha := 28
  , prooftext := 107 }

def teikuHits : List MoveHit :=
  [⟨7, 8, .teiku⟩, ⟨64, 9, .teiku⟩, ⟨105, 3, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨7, 10, .teyuvta⟩, ⟨21, 2, .teyuvta⟩, ⟨21, 5, .teyuvta⟩, ⟨28, 14, .teyuvta⟩, ⟨61, 5, .teyuvta⟩, ⟨85, 14, .teyuvta⟩, ⟨100, 8, .teyuvta⟩, ⟨100, 9, .teyuvta⟩, ⟨100, 11, .teyuvta⟩, ⟨108, 2, .teyuvta⟩, ⟨108, 7, .teyuvta⟩, ⟨110, 10, .teyuvta⟩, ⟨111, 3, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .sukkah Talmud.Bavli.Sukkah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .sukkah Talmud.Bavli.Sukkah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Sukkah
