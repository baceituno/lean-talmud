import Talmud.Kernel.Fault
import Talmud.Bavli.Chagigah

/-! # Kernel-checked faults and open dialectical gaps in Chagigah (3 items) -/

namespace Talmud.Faults.Chagigah

def faults : List Fault :=
  [⟨.chagigah, 52, 3, .danglingTanakhRef, .provedReference⟩
  , ⟨.chagigah, 6, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.chagigah, 11, 14, .openTeiku, .provedTextMarker⟩]

theorem fault_count : faults.length = 3 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Chagigah.tree) = true := by decide +kernel

end Talmud.Faults.Chagigah
