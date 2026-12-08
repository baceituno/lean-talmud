import Talmud.Kernel.Fault
import Talmud.Bavli.RoshHashanah

/-! # Kernel-checked faults and open dialectical gaps in Rosh Hashanah (2 items) -/

namespace Talmud.Faults.RoshHashanah

def faults : List Fault :=
  [⟨.roshHashanah, 58, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.roshHashanah, 38, 7, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 2 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.RoshHashanah.tree) = true := by decide +kernel

end Talmud.Faults.RoshHashanah
