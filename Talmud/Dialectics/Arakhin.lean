import Talmud.Kernel.Dialectics
import Talmud.Bavli.Arakhin

/-! # Dialectical audit of Arakhin -/

namespace Talmud.Dialectics.Arakhin

def summary : DialecticsSummary :=
  { tractate := .arakhin
  , mishnah := 55
  , gemara := 52
  , beraita := 63
  , kushya := 61
  , terutz := 26
  , teyuvta := 1
  , teiku := 6
  , machloket := 12
  , halakha := 7
  , prooftext := 200 }

def teikuHits : List MoveHit :=
  [⟨8, 12, .teiku⟩, ⟨8, 14, .teiku⟩, ⟨8, 15, .teiku⟩, ⟨14, 2, .teiku⟩, ⟨37, 1, .teiku⟩, ⟨49, 10, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨64, 21, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .arakhin Talmud.Bavli.Arakhin.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .arakhin Talmud.Bavli.Arakhin.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Arakhin
