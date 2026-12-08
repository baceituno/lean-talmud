import Talmud.Kernel.Fault
import Talmud.Bavli.Horayot

/-! # Kernel-checked faults and open dialectical gaps in Horayot (7 items) -/

namespace Talmud.Faults.Horayot

def faults : List Fault :=
  [⟨.horayot, 20, 20, .danglingTanakhRef, .provedReference⟩
  , ⟨.horayot, 4, 20, .openTeiku, .provedTextMarker⟩
  , ⟨.horayot, 5, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.horayot, 13, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.horayot, 20, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.horayot, 26, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.horayot, 5, 7, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 7 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Horayot.tree) = true := by decide +kernel

end Talmud.Faults.Horayot
