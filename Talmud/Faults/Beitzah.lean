import Talmud.Kernel.Fault
import Talmud.Bavli.Beitzah

/-! # Kernel-checked faults and open dialectical gaps in Beitzah (5 items) -/

namespace Talmud.Faults.Beitzah

def faults : List Fault :=
  [⟨.beitzah, 14, 8, .danglingMishnahRef, .provedReference⟩
  , ⟨.beitzah, 27, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.beitzah, 70, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.beitzah, 34, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.beitzah, 48, 5, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 5 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Beitzah.tree) = true := by decide +kernel

end Talmud.Faults.Beitzah
