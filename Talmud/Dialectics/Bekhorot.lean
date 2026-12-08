import Talmud.Kernel.Dialectics
import Talmud.Bavli.Bekhorot

/-! # Dialectical audit of Bekhorot -/

namespace Talmud.Dialectics.Bekhorot

def summary : DialecticsSummary :=
  { tractate := .bekhorot
  , mishnah := 83
  , gemara := 81
  , beraita := 76
  , kushya := 74
  , terutz := 36
  , teyuvta := 11
  , teiku := 4
  , machloket := 49
  , halakha := 35
  , prooftext := 133 }

def teikuHits : List MoveHit :=
  [⟨47, 4, .teiku⟩, ⟨67, 12, .teiku⟩, ⟨76, 3, .teiku⟩, ⟨108, 4, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨8, 6, .teyuvta⟩, ⟨16, 13, .teyuvta⟩, ⟨30, 3, .teyuvta⟩, ⟨31, 10, .teyuvta⟩, ⟨32, 2, .teyuvta⟩, ⟨32, 3, .teyuvta⟩, ⟨41, 8, .teyuvta⟩, ⟨54, 11, .teyuvta⟩, ⟨79, 7, .teyuvta⟩, ⟨91, 8, .teyuvta⟩, ⟨108, 1, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .bekhorot Talmud.Bavli.Bekhorot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .bekhorot Talmud.Bavli.Bekhorot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Bekhorot
