import Talmud.Kernel.Dialectics
import Talmud.Bavli.AvodahZarah

/-! # Dialectical audit of Avodah Zarah -/

namespace Talmud.Dialectics.AvodahZarah

def summary : DialecticsSummary :=
  { tractate := .avodahZarah
  , mishnah := 57
  , gemara := 53
  , beraita := 94
  , kushya := 123
  , terutz := 41
  , teyuvta := 6
  , teiku := 9
  , machloket := 62
  , halakha := 44
  , prooftext := 180 }

def teikuHits : List MoveHit :=
  [⟨27, 5, .teiku⟩, ⟨80, 9, .teiku⟩, ⟨90, 20, .teiku⟩, ⟨92, 12, .teiku⟩, ⟨92, 17, .teiku⟩, ⟨102, 22, .teiku⟩, ⟨103, 1, .teiku⟩, ⟨124, 7, .teiku⟩, ⟨134, 7, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨31, 2, .teyuvta⟩, ⟨31, 6, .teyuvta⟩, ⟨31, 7, .teyuvta⟩, ⟨47, 11, .teyuvta⟩, ⟨114, 6, .teyuvta⟩, ⟨134, 5, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .avodahZarah Talmud.Bavli.AvodahZarah.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .avodahZarah Talmud.Bavli.AvodahZarah.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.AvodahZarah
