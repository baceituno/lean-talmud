import Talmud.Kernel.Fault
import Talmud.Bavli.Arakhin

/-! # Kernel-checked faults and open dialectical gaps in Arakhin (9 items) -/

namespace Talmud.Faults.Arakhin

def faults : List Fault :=
  [⟨.arakhin, 32, 3, .danglingTanakhRef, .provedReference⟩
  , ⟨.arakhin, 58, 19, .danglingTanakhRef, .provedReference⟩
  , ⟨.arakhin, 8, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 8, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 8, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 14, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 37, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 49, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.arakhin, 64, 21, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 9 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Arakhin.tree) = true := by decide +kernel

end Talmud.Faults.Arakhin
