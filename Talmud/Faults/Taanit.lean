import Talmud.Kernel.Fault
import Talmud.Bavli.Taanit

/-! # Kernel-checked faults and open dialectical gaps in Taanit (6 items) -/

namespace Talmud.Faults.Taanit

def faults : List Fault :=
  [⟨.taanit, 14, 16, .danglingTanakhRef, .provedReference⟩
  , ⟨.taanit, 43, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.taanit, 26, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.taanit, 52, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.taanit, 57, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.taanit, 57, 10, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 6 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Taanit.tree) = true := by decide +kernel

end Talmud.Faults.Taanit
