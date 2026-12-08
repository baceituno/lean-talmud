import Talmud.Kernel.Dialectics
import Talmud.Bavli.Taanit

/-! # Dialectical audit of Taanit -/

namespace Talmud.Dialectics.Taanit

def summary : DialecticsSummary :=
  { tractate := .taanit
  , mishnah := 27
  , gemara := 8
  , beraita := 73
  , kushya := 40
  , terutz := 19
  , teyuvta := 4
  , teiku := 1
  , machloket := 11
  , halakha := 22
  , prooftext := 178 }

def teikuHits : List MoveHit :=
  [⟨43, 8, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨26, 8, .teyuvta⟩, ⟨52, 10, .teyuvta⟩, ⟨57, 6, .teyuvta⟩, ⟨57, 10, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .taanit Talmud.Bavli.Taanit.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .taanit Talmud.Bavli.Taanit.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Taanit
