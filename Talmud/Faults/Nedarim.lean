import Talmud.Kernel.Fault
import Talmud.Bavli.Nedarim

/-! # Kernel-checked faults and open dialectical gaps in Nedarim (13 items) -/

namespace Talmud.Faults.Nedarim

def faults : List Fault :=
  [⟨.nedarim, 10, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 10, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 28, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 29, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 34, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 57, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 100, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 156, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 156, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 156, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 179, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 180, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.nedarim, 180, 6, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 13 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Nedarim.tree) = true := by decide +kernel

end Talmud.Faults.Nedarim
