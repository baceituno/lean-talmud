import Talmud.Kernel.Dialectics
import Talmud.Bavli.Yevamot

/-! # Dialectical audit of Yevamot -/

namespace Talmud.Dialectics.Yevamot

def summary : DialecticsSummary :=
  { tractate := .yevamot
  , mishnah := 119
  , gemara := 97
  , beraita := 128
  , kushya := 114
  , terutz := 46
  , teyuvta := 19
  , teiku := 7
  , machloket := 75
  , halakha := 81
  , prooftext := 253 }

def teikuHits : List MoveHit :=
  [⟨103, 1, .teiku⟩, ⟨103, 3, .teiku⟩, ⟨165, 4, .teiku⟩, ⟨202, 19, .teiku⟩, ⟨225, 3, .teiku⟩, ⟨231, 2, .teiku⟩, ⟨232, 7, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨26, 10, .teyuvta⟩, ⟨36, 19, .teyuvta⟩, ⟨39, 17, .teyuvta⟩, ⟨40, 2, .teyuvta⟩, ⟨40, 3, .teyuvta⟩, ⟨65, 4, .teyuvta⟩, ⟨70, 4, .teyuvta⟩, ⟨79, 30, .teyuvta⟩, ⟨81, 3, .teyuvta⟩, ⟨100, 11, .teyuvta⟩, ⟨101, 1, .teyuvta⟩, ⟨104, 8, .teyuvta⟩, ⟨104, 10, .teyuvta⟩, ⟨121, 17, .teyuvta⟩, ⟨123, 2, .teyuvta⟩, ⟨142, 11, .teyuvta⟩, ⟨160, 1, .teyuvta⟩, ⟨199, 15, .teyuvta⟩, ⟨219, 11, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .yevamot Talmud.Bavli.Yevamot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .yevamot Talmud.Bavli.Yevamot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Yevamot
