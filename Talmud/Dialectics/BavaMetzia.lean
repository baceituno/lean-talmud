import Talmud.Kernel.Dialectics
import Talmud.Bavli.BavaMetzia

/-! # Dialectical audit of Bava Metzia -/

namespace Talmud.Dialectics.BavaMetzia

def summary : DialecticsSummary :=
  { tractate := .bavaMetzia
  , mishnah := 101
  , gemara := 97
  , beraita := 126
  , kushya := 177
  , terutz := 106
  , teyuvta := 19
  , teiku := 13
  , machloket := 80
  , halakha := 54
  , prooftext := 158 }

def teikuHits : List MoveHit :=
  [⟨40, 18, .teiku⟩, ⟨59, 4, .teiku⟩, ⟨67, 5, .teiku⟩, ⟨84, 3, .teiku⟩, ⟨86, 6, .teiku⟩, ⟨112, 1, .teiku⟩, ⟨154, 2, .teiku⟩, ⟨181, 7, .teiku⟩, ⟨195, 13, .teiku⟩, ⟨209, 13, .teiku⟩, ⟨210, 1, .teiku⟩, ⟨232, 4, .teiku⟩, ⟨236, 4, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨23, 11, .teyuvta⟩, ⟨25, 4, .teyuvta⟩, ⟨25, 7, .teyuvta⟩, ⟨26, 2, .teyuvta⟩, ⟨26, 4, .teyuvta⟩, ⟨30, 16, .teyuvta⟩, ⟨30, 17, .teyuvta⟩, ⟨43, 6, .teyuvta⟩, ⟨43, 13, .teyuvta⟩, ⟨44, 3, .teyuvta⟩, ⟨56, 2, .teyuvta⟩, ⟨66, 13, .teyuvta⟩, ⟨68, 5, .teyuvta⟩, ⟨94, 8, .teyuvta⟩, ⟨189, 14, .teyuvta⟩, ⟨193, 6, .teyuvta⟩, ⟨212, 9, .teyuvta⟩, ⟨220, 6, .teyuvta⟩, ⟨231, 7, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .bavaMetzia Talmud.Bavli.BavaMetzia.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .bavaMetzia Talmud.Bavli.BavaMetzia.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.BavaMetzia
