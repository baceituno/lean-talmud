import Talmud.Kernel.Dialectics
import Talmud.Bavli.Nazir

/-! # Dialectical audit of Nazir -/

namespace Talmud.Dialectics.Nazir

def summary : DialecticsSummary :=
  { tractate := .nazir
  , mishnah := 66
  , gemara := 61
  , beraita := 30
  , kushya := 36
  , terutz := 10
  , teyuvta := 4
  , teiku := 8
  , machloket := 19
  , halakha := 2
  , prooftext := 92 }

def teikuHits : List MoveHit :=
  [⟨24, 8, .teiku⟩, ⟨33, 2, .teiku⟩, ⟨59, 9, .teiku⟩, ⟨82, 13, .teiku⟩, ⟨99, 8, .teiku⟩, ⟨100, 11, .teiku⟩, ⟨101, 4, .teiku⟩, ⟨126, 10, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨28, 1, .teyuvta⟩, ⟨32, 8, .teyuvta⟩, ⟨37, 4, .teyuvta⟩, ⟨72, 4, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .nazir Talmud.Bavli.Nazir.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .nazir Talmud.Bavli.Nazir.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Nazir
