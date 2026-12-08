import Talmud.Kernel.Fault
import Talmud.Bavli.Sotah

/-! # Kernel-checked faults and open dialectical gaps in Sotah (15 items) -/

namespace Talmud.Faults.Sotah

def faults : List Fault :=
  [⟨.sotah, 52, 10, .danglingTanakhRef, .provedReference⟩
  , ⟨.sotah, 72, 4, .danglingTanakhRef, .provedReference⟩
  , ⟨.sotah, 74, 11, .danglingTanakhRef, .provedReference⟩
  , ⟨.sotah, 6, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 6, 19, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 6, 20, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 7, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 34, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 34, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 34, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 38, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 52, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.sotah, 61, 17, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sotah, 71, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sotah, 93, 7, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 15 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Sotah.tree) = true := by decide +kernel

end Talmud.Faults.Sotah
