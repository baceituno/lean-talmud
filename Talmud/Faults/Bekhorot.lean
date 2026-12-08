import Talmud.Kernel.Fault
import Talmud.Bavli.Bekhorot

/-! # Kernel-checked faults and open dialectical gaps in Bekhorot (15 items) -/

namespace Talmud.Faults.Bekhorot

def faults : List Fault :=
  [⟨.bekhorot, 47, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bekhorot, 67, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.bekhorot, 76, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bekhorot, 108, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bekhorot, 8, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 16, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 30, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 31, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 32, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 32, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 41, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 54, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 79, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 91, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bekhorot, 108, 1, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 15 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Bekhorot.tree) = true := by decide +kernel

end Talmud.Faults.Bekhorot
