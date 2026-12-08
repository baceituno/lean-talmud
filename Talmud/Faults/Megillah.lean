import Talmud.Kernel.Fault
import Talmud.Bavli.Megillah

/-! # Kernel-checked faults and open dialectical gaps in Megillah (7 items) -/

namespace Talmud.Faults.Megillah

def faults : List Fault :=
  [⟨.megillah, 19, 18, .danglingTanakhRef, .provedReference⟩
  , ⟨.megillah, 19, 28, .danglingTanakhRef, .provedReference⟩
  , ⟨.megillah, 39, 4, .danglingTanakhRef, .provedReference⟩
  , ⟨.megillah, 52, 15, .danglingTanakhRef, .provedReference⟩
  , ⟨.megillah, 2, 21, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.megillah, 28, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.megillah, 38, 8, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 7 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Megillah.tree) = true := by decide +kernel

end Talmud.Faults.Megillah
