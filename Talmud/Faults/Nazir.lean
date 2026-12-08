import Talmud.Kernel.Fault
import Talmud.Bavli.Nazir

/-! # Kernel-checked faults and open dialectical gaps in Nazir (15 items) -/

namespace Talmud.Faults.Nazir

def faults : List Fault :=
  [⟨.nazir, 65, 0, .emptyAmudInSpan, .provedStructure⟩
  , ⟨.nazir, 88, 10, .danglingTanakhRef, .provedReference⟩
  , ⟨.nazir, 88, 11, .danglingTanakhRef, .provedReference⟩
  , ⟨.nazir, 24, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 33, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 59, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 82, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 99, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 100, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 101, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 126, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.nazir, 28, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nazir, 32, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nazir, 37, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nazir, 72, 4, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 15 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Nazir.tree) = true := by decide +kernel

end Talmud.Faults.Nazir
