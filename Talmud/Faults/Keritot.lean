import Talmud.Kernel.Fault
import Talmud.Bavli.Keritot

/-! # Kernel-checked faults and open dialectical gaps in Keritot (3 items) -/

namespace Talmud.Faults.Keritot

def faults : List Fault :=
  [⟨.keritot, 24, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.keritot, 42, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.keritot, 54, 23, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 3 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Keritot.tree) = true := by decide +kernel

end Talmud.Faults.Keritot
