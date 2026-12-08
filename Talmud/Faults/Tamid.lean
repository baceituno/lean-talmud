import Talmud.Kernel.Fault
import Talmud.Bavli.Tamid

/-! # Kernel-checked faults and open dialectical gaps in Tamid (2 items) -/

namespace Talmud.Faults.Tamid

def faults : List Fault :=
  [⟨.tamid, 49, 0, .nonStandardStart, .provedStructure⟩
  , ⟨.tamid, 3, 0, .unmappedMishnah, .provedReference⟩]

theorem fault_count : faults.length = 2 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Tamid.tree) = true := by decide +kernel

end Talmud.Faults.Tamid
