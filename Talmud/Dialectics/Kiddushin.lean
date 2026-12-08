import Talmud.Kernel.Dialectics
import Talmud.Bavli.Kiddushin

/-! # Dialectical audit of Kiddushin -/

namespace Talmud.Dialectics.Kiddushin

def summary : DialecticsSummary :=
  { tractate := .kiddushin
  , mishnah := 47
  , gemara := 47
  , beraita := 103
  , kushya := 87
  , terutz := 61
  , teyuvta := 11
  , teiku := 8
  , machloket := 60
  , halakha := 25
  , prooftext := 265 }

def teikuHits : List MoveHit :=
  [⟨10, 10, .teiku⟩, ⟨13, 6, .teiku⟩, ⟨13, 7, .teiku⟩, ⟨13, 8, .teiku⟩, ⟨13, 9, .teiku⟩, ⟨15, 11, .teiku⟩, ⟨15, 13, .teiku⟩, ⟨42, 9, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨31, 9, .teyuvta⟩, ⟨86, 6, .teyuvta⟩, ⟨86, 9, .teyuvta⟩, ⟨100, 11, .teyuvta⟩, ⟨101, 5, .teyuvta⟩, ⟨102, 4, .teyuvta⟩, ⟨117, 9, .teyuvta⟩, ⟨119, 6, .teyuvta⟩, ⟨124, 10, .teyuvta⟩, ⟨125, 7, .teyuvta⟩, ⟨161, 9, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .kiddushin Talmud.Bavli.Kiddushin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .kiddushin Talmud.Bavli.Kiddushin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Kiddushin
