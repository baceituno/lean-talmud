import Talmud.Kernel.Dialectics
import Talmud.Bavli.BavaBatra

/-! # Dialectical audit of Bava Batra -/

namespace Talmud.Dialectics.BavaBatra

def summary : DialecticsSummary :=
  { tractate := .bavaBatra
  , mishnah := 99
  , gemara := 98
  , beraita := 155
  , kushya := 162
  , terutz := 61
  , teyuvta := 11
  , teiku := 26
  , machloket := 108
  , halakha := 98
  , prooftext := 252 }

def teikuHits : List MoveHit :=
  [⟨39, 13, .teiku⟩, ⟨41, 11, .teiku⟩, ⟨105, 2, .teiku⟩, ⟨105, 3, .teiku⟩, ⟨123, 1, .teiku⟩, ⟨131, 5, .teiku⟩, ⟨136, 12, .teiku⟩, ⟨136, 13, .teiku⟩, ⟨136, 14, .teiku⟩, ⟨164, 12, .teiku⟩, ⟨165, 1, .teiku⟩, ⟨175, 5, .teiku⟩, ⟨204, 10, .teiku⟩, ⟨205, 1, .teiku⟩, ⟨205, 3, .teiku⟩, ⟨207, 5, .teiku⟩, ⟨207, 7, .teiku⟩, ⟨263, 6, .teiku⟩, ⟨269, 3, .teiku⟩, ⟨286, 7, .teiku⟩, ⟨290, 9, .teiku⟩, ⟨295, 15, .teiku⟩, ⟨295, 16, .teiku⟩, ⟨296, 1, .teiku⟩, ⟨300, 3, .teiku⟩, ⟨331, 7, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨37, 5, .teyuvta⟩, ⟨90, 4, .teyuvta⟩, ⟨160, 9, .teyuvta⟩, ⟨252, 4, .teyuvta⟩, ⟨252, 5, .teyuvta⟩, ⟨255, 1, .teyuvta⟩, ⟨257, 8, .teyuvta⟩, ⟨263, 3, .teyuvta⟩, ⟨284, 7, .teyuvta⟩, ⟨284, 9, .teyuvta⟩, ⟨307, 13, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .bavaBatra Talmud.Bavli.BavaBatra.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .bavaBatra Talmud.Bavli.BavaBatra.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.BavaBatra
