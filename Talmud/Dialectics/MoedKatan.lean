import Talmud.Kernel.Dialectics
import Talmud.Bavli.MoedKatan

/-! # Dialectical audit of Moed Katan -/

namespace Talmud.Dialectics.MoedKatan

def summary : DialecticsSummary :=
  { tractate := .moedKatan
  , mishnah := 22
  , gemara := 22
  , beraita := 85
  , kushya := 59
  , terutz := 17
  , teyuvta := 1
  , teiku := 9
  , machloket := 8
  , halakha := 33
  , prooftext := 89 }

def teikuHits : List MoveHit :=
  [⟨7, 16, .teiku⟩, ⟨26, 10, .teiku⟩, ⟨28, 7, .teiku⟩, ⟨28, 23, .teiku⟩, ⟨29, 1, .teiku⟩, ⟨29, 4, .teiku⟩, ⟨29, 6, .teiku⟩, ⟨29, 9, .teiku⟩, ⟨42, 6, .teiku⟩]

def teyuvtaHits : List MoveHit :=
  [⟨38, 4, .teyuvta⟩]

theorem teiku_count : teikuHits.length = summary.teiku := by decide +kernel
theorem teyuvta_count : teyuvtaHits.length = summary.teyuvta := by decide +kernel
theorem teiku_valid : hitsAllValid .moedKatan Talmud.Bavli.MoedKatan.tree teikuHits = true := by decide +kernel
theorem teyuvta_valid : hitsAllValid .moedKatan Talmud.Bavli.MoedKatan.tree teyuvtaHits = true := by decide +kernel

end Talmud.Dialectics.MoedKatan
