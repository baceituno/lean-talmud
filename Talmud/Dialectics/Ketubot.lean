import Talmud.Kernel.Dialectics
import Talmud.Bavli.Ketubot

/-! # Dialectical audit of Ketubot -/

namespace Talmud.Dialectics.Ketubot

def summary : DialecticsSummary :=
  { tractate := .ketubot
  , mishnah := 101
  , gemara := 94
  , beraita := 112
  , kushya := 165
  , terutz := 71
  , teyuvta := 16
  , teiku := 13
  , machloket := 69
  , halakha := 110
  , prooftext := 127 }

def teikuHits : List MoveHit :=
  [⟨76, 4, .teiku⟩, ⟨105, 4, .teiku⟩, ⟨105, 13, .teiku⟩, ⟨106, 1, .teiku⟩, ⟨106, 2, .teiku⟩, ⟨106, 5, .teiku⟩, ⟨110, 10, .teiku⟩, ⟨130, 4, .teiku⟩, ⟨131, 9, .teiku⟩, ⟨158, 1, .teiku⟩, ⟨173, 8, .teiku⟩, ⟨204, 18, .teiku⟩, ⟨206, 14, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨25, 10, .teyuvta⟩, ⟨81, 5, .teyuvta⟩, ⟨81, 6, .teyuvta⟩, ⟨84, 12, .teyuvta⟩, ⟨95, 10, .teyuvta⟩, ⟨113, 9, .teyuvta⟩, ⟨134, 12, .teyuvta⟩, ⟨144, 6, .teyuvta⟩, ⟨145, 7, .teyuvta⟩, ⟨177, 19, .teyuvta⟩, ⟨178, 5, .teyuvta⟩, ⟨185, 3, .teyuvta⟩, ⟨187, 4, .teyuvta⟩, ⟨201, 10, .teyuvta⟩, ⟨215, 7, .teyuvta⟩, ⟨215, 11, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .ketubot Talmud.Bavli.Ketubot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .ketubot Talmud.Bavli.Ketubot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Ketubot
