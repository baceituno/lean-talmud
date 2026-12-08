import Talmud.Kernel.Dialectics
import Talmud.Bavli.Yoma

/-! # Dialectical audit of Yoma -/

namespace Talmud.Dialectics.Yoma

def summary : DialecticsSummary :=
  { tractate := .yoma
  , mishnah := 47
  , gemara := 41
  , beraita := 147
  , kushya := 124
  , terutz := 43
  , teyuvta := 9
  , teiku := 10
  , machloket := 45
  , halakha := 7
  , prooftext := 336 }

def teikuHits : List MoveHit :=
  [⟨43, 1, .teiku⟩, ⟨60, 4, .teiku⟩, ⟨93, 9, .teiku⟩, ⟨93, 11, .teiku⟩, ⟨93, 12, .teiku⟩, ⟨94, 1, .teiku⟩, ⟨94, 2, .teiku⟩, ⟨94, 8, .teiku⟩, ⟨95, 1, .teiku⟩, ⟨96, 5, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨11, 3, .teyuvta⟩, ⟨18, 9, .teyuvta⟩, ⟨21, 3, .teyuvta⟩, ⟨36, 13, .teyuvta⟩, ⟨80, 1, .teyuvta⟩, ⟨83, 7, .teyuvta⟩, ⟨96, 1, .teyuvta⟩, ⟨106, 6, .teyuvta⟩, ⟨173, 10, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .yoma Talmud.Bavli.Yoma.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .yoma Talmud.Bavli.Yoma.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Yoma
