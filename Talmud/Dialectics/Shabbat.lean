import Talmud.Kernel.Dialectics
import Talmud.Bavli.Shabbat

/-! # Dialectical audit of Shabbat -/

namespace Talmud.Dialectics.Shabbat

def summary : DialecticsSummary :=
  { tractate := .shabbat
  , mishnah := 138
  , gemara := 138
  , beraita := 249
  , kushya := 263
  , terutz := 110
  , teyuvta := 20
  , teiku := 22
  , machloket := 142
  , halakha := 78
  , prooftext := 307 }

def teikuHits : List MoveHit :=
  [⟨8, 16, .teiku⟩, ⟨9, 4, .teiku⟩, ⟨75, 4, .teiku⟩, ⟨90, 5, .teiku⟩, ⟨97, 10, .teiku⟩, ⟨102, 2, .teiku⟩, ⟨121, 5, .teiku⟩, ⟨129, 9, .teiku⟩, ⟨131, 20, .teiku⟩, ⟨153, 4, .teiku⟩, ⟨153, 5, .teiku⟩, ⟨158, 1, .teiku⟩, ⟨159, 8, .teiku⟩, ⟨165, 2, .teiku⟩, ⟨171, 4, .teiku⟩, ⟨180, 6, .teiku⟩, ⟨197, 13, .teiku⟩, ⟨198, 1, .teiku⟩, ⟨221, 7, .teiku⟩, ⟨257, 10, .teiku⟩, ⟨257, 11, .teiku⟩, ⟨304, 14, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨15, 15, .teyuvta⟩, ⟨17, 3, .teyuvta⟩, ⟨39, 10, .teyuvta⟩, ⟨43, 1, .teyuvta⟩, ⟨57, 11, .teyuvta⟩, ⟨78, 2, .teyuvta⟩, ⟨78, 4, .teyuvta⟩, ⟨84, 10, .teyuvta⟩, ⟨99, 18, .teyuvta⟩, ⟨100, 1, .teyuvta⟩, ⟨109, 5, .teyuvta⟩, ⟨137, 2, .teyuvta⟩, ⟨137, 5, .teyuvta⟩, ⟨162, 3, .teyuvta⟩, ⟨228, 4, .teyuvta⟩, ⟨228, 6, .teyuvta⟩, ⟨229, 6, .teyuvta⟩, ⟨282, 8, .teyuvta⟩, ⟨309, 1, .teyuvta⟩, ⟨309, 7, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .shabbat Talmud.Bavli.Shabbat.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .shabbat Talmud.Bavli.Shabbat.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Shabbat
