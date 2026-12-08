import Talmud.Kernel.Dialectics
import Talmud.Bavli.Menachot

/-! # Dialectical audit of Menachot -/

namespace Talmud.Dialectics.Menachot

def summary : DialecticsSummary :=
  { tractate := .menachot
  , mishnah := 103
  , gemara := 98
  , beraita := 164
  , kushya := 148
  , terutz := 59
  , teyuvta := 8
  , teiku := 28
  , machloket := 82
  , halakha := 18
  , prooftext := 360 }

def teikuHits : List MoveHit :=
  [⟨20, 14, .teiku⟩, ⟨20, 15, .teiku⟩, ⟨20, 16, .teiku⟩, ⟨20, 17, .teiku⟩, ⟨44, 11, .teiku⟩, ⟨46, 15, .teiku⟩, ⟨51, 18, .teiku⟩, ⟨51, 19, .teiku⟩, ⟨52, 2, .teiku⟩, ⟨61, 4, .teiku⟩, ⟨75, 11, .teiku⟩, ⟨90, 4, .teiku⟩, ⟨91, 5, .teiku⟩, ⟨112, 12, .teiku⟩, ⟨112, 14, .teiku⟩, ⟨118, 2, .teiku⟩, ⟨136, 3, .teiku⟩, ⟨136, 10, .teiku⟩, ⟨136, 13, .teiku⟩, ⟨137, 10, .teiku⟩, ⟨150, 2, .teiku⟩, ⟨153, 24, .teiku⟩, ⟨169, 7, .teiku⟩, ⟨169, 8, .teiku⟩, ⟨169, 10, .teiku⟩, ⟨170, 6, .teiku⟩, ⟨172, 15, .teiku⟩, ⟨207, 1, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨8, 2, .teyuvta⟩, ⟨16, 9, .teyuvta⟩, ⟨17, 13, .teyuvta⟩, ⟨50, 16, .teyuvta⟩, ⟨51, 4, .teyuvta⟩, ⟨51, 5, .teyuvta⟩, ⟨107, 3, .teyuvta⟩, ⟨166, 13, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .menachot Talmud.Bavli.Menachot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .menachot Talmud.Bavli.Menachot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Menachot
