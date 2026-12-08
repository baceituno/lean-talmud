import Talmud.Kernel.Dialectics
import Talmud.Bavli.Nedarim

/-! # Dialectical audit of Nedarim -/

namespace Talmud.Dialectics.Nedarim

def summary : DialecticsSummary :=
  { tractate := .nedarim
  , mishnah := 100
  , gemara := 89
  , beraita := 47
  , kushya := 70
  , terutz := 19
  , teyuvta := 13
  , teiku := 0
  , machloket := 29
  , halakha := 21
  , prooftext := 120 }

def teikuHits : List MoveHit :=
  []

def teyuvtaHits : List MoveHit :=
  [⟨10, 2, .teyuvta⟩, ⟨10, 5, .teyuvta⟩, ⟨28, 5, .teyuvta⟩, ⟨29, 1, .teyuvta⟩, ⟨34, 1, .teyuvta⟩, ⟨57, 3, .teyuvta⟩, ⟨100, 9, .teyuvta⟩, ⟨156, 5, .teyuvta⟩, ⟨156, 7, .teyuvta⟩, ⟨156, 9, .teyuvta⟩, ⟨179, 4, .teyuvta⟩, ⟨180, 5, .teyuvta⟩, ⟨180, 6, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .nedarim Talmud.Bavli.Nedarim.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .nedarim Talmud.Bavli.Nedarim.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Nedarim
