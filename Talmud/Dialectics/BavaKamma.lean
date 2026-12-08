import Talmud.Kernel.Dialectics
import Talmud.Bavli.BavaKamma

/-! # Dialectical audit of Bava Kamma -/

namespace Talmud.Dialectics.BavaKamma

def summary : DialecticsSummary :=
  { tractate := .bavaKamma
  , mishnah := 88
  , gemara := 80
  , beraita := 162
  , kushya := 153
  , terutz := 82
  , teyuvta := 14
  , teiku := 24
  , machloket := 84
  , halakha := 50
  , prooftext := 201 }

def teikuHits : List MoveHit :=
  [⟨17, 3, .teiku⟩, ⟨36, 5, .teiku⟩, ⟨36, 7, .teiku⟩, ⟨36, 14, .teiku⟩, ⟨36, 15, .teiku⟩, ⟨37, 6, .teiku⟩, ⟨73, 6, .teiku⟩, ⟨85, 14, .teiku⟩, ⟨101, 8, .teiku⟩, ⟨101, 11, .teiku⟩, ⟨115, 1, .teiku⟩, ⟨122, 7, .teiku⟩, ⟨122, 10, .teiku⟩, ⟨155, 24, .teiku⟩, ⟨155, 25, .teiku⟩, ⟨169, 14, .teiku⟩, ⟨190, 7, .teiku⟩, ⟨214, 8, .teiku⟩, ⟨215, 6, .teiku⟩, ⟨215, 8, .teiku⟩, ⟨215, 12, .teiku⟩, ⟨219, 3, .teiku⟩, ⟨226, 2, .teiku⟩, ⟨237, 4, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨26, 4, .teyuvta⟩, ⟨29, 8, .teyuvta⟩, ⟨29, 10, .teyuvta⟩, ⟨29, 11, .teyuvta⟩, ⟨69, 9, .teyuvta⟩, ⟨69, 11, .teyuvta⟩, ⟨87, 2, .teyuvta⟩, ⟨96, 3, .teyuvta⟩, ⟨104, 5, .teyuvta⟩, ⟨111, 5, .teyuvta⟩, ⟨130, 3, .teyuvta⟩, ⟨221, 3, .teyuvta⟩, ⟨221, 9, .teyuvta⟩, ⟨221, 10, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .bavaKamma Talmud.Bavli.BavaKamma.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .bavaKamma Talmud.Bavli.BavaKamma.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.BavaKamma
