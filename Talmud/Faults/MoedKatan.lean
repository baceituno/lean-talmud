import Talmud.Kernel.Fault
import Talmud.Bavli.MoedKatan

/-! # Kernel-checked faults and open dialectical gaps in Moed Katan (10 items) -/

namespace Talmud.Faults.MoedKatan

def faults : List Fault :=
  [⟨.moedKatan, 7, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 26, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 28, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 28, 23, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 29, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 29, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 29, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 29, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 42, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.moedKatan, 38, 4, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 10 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.MoedKatan.tree) = true := by decide +kernel

end Talmud.Faults.MoedKatan
