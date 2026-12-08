import Talmud.Kernel.Fault
import Talmud.Bavli.Meilah

/-! # Kernel-checked faults and open dialectical gaps in Meilah (2 items) -/

namespace Talmud.Faults.Meilah

def faults : List Fault :=
  [⟨.meilah, 5, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.meilah, 4, 8, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 2 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Meilah.tree) = true := by decide +kernel

end Talmud.Faults.Meilah
