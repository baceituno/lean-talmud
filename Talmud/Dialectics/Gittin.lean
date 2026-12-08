import Talmud.Kernel.Dialectics
import Talmud.Bavli.Gittin

/-! # Dialectical audit of Gittin -/

namespace Talmud.Dialectics.Gittin

def summary : DialecticsSummary :=
  { tractate := .gittin
  , mishnah := 88
  , gemara := 81
  , beraita := 110
  , kushya := 134
  , terutz := 63
  , teyuvta := 9
  , teiku := 9
  , machloket := 70
  , halakha := 51
  , prooftext := 102 }

def teikuHits : List MoveHit :=
  [⟨28, 4, .teiku⟩, ⟨30, 6, .teiku⟩, ⟨30, 7, .teiku⟩, ⟨39, 8, .teiku⟩, ⟨63, 3, .teiku⟩, ⟨87, 11, .teiku⟩, ⟨125, 22, .teiku⟩, ⟨164, 3, .teiku⟩, ⟨168, 26, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨54, 8, .teyuvta⟩, ⟨81, 9, .teyuvta⟩, ⟨81, 10, .teyuvta⟩, ⟨98, 4, .teyuvta⟩, ⟨105, 4, .teyuvta⟩, ⟨115, 2, .teyuvta⟩, ⟨144, 14, .teyuvta⟩, ⟨146, 19, .teyuvta⟩, ⟨159, 9, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .gittin Talmud.Bavli.Gittin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .gittin Talmud.Bavli.Gittin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Gittin
