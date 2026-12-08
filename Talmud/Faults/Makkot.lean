import Talmud.Kernel.Fault
import Talmud.Bavli.Makkot

/-! # Kernel-checked faults and open dialectical gaps in Makkot (3 items) -/

namespace Talmud.Faults.Makkot

def faults : List Fault :=
  [⟨.makkot, 22, 13, .danglingTanakhRef, .provedReference⟩
  , ⟨.makkot, 12, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.makkot, 37, 14, .openTeiku, .provedTextMarker⟩]

theorem fault_count : faults.length = 3 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Makkot.tree) = true := by decide +kernel

end Talmud.Faults.Makkot
