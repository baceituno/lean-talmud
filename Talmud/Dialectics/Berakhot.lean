import Talmud.Kernel.Dialectics
import Talmud.Bavli.Berakhot

/-! # Dialectical audit of Berakhot -/

namespace Talmud.Dialectics.Berakhot

def summary : DialecticsSummary :=
  { tractate := .berakhot
  , mishnah := 49
  , gemara := 34
  , beraita := 192
  , kushya := 141
  , terutz := 81
  , teyuvta := 10
  , teiku := 3
  , machloket := 52
  , halakha := 67
  , prooftext := 437 }

def teikuHits : List MoveHit :=
  [⟨14, 28, .teiku⟩, ⟨49, 10, .teiku⟩, ⟨83, 10, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨19, 34, .teyuvta⟩, ⟨40, 6, .teyuvta⟩, ⟨45, 9, .teyuvta⟩, ⟨45, 22, .teyuvta⟩, ⟨45, 23, .teyuvta⟩, ⟨66, 8, .teyuvta⟩, ⟨69, 17, .teyuvta⟩, ⟨72, 9, .teyuvta⟩, ⟨72, 10, .teyuvta⟩, ⟨84, 16, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .berakhot Talmud.Bavli.Berakhot.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .berakhot Talmud.Bavli.Berakhot.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.Berakhot
