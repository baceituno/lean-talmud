import Talmud.Kernel.Fault
import Talmud.Bavli.Zevachim

/-! # Kernel-checked faults and open dialectical gaps in Zevachim (29 items) -/

namespace Talmud.Faults.Zevachim

def faults : List Fault :=
  [⟨.zevachim, 114, 10, .danglingTanakhRef, .provedReference⟩
  , ⟨.zevachim, 114, 5, .danglingTanakhRef, .provedReference⟩
  , ⟨.zevachim, 116, 11, .danglingTanakhRef, .provedReference⟩
  , ⟨.zevachim, 188, 4, .danglingTanakhRef, .provedReference⟩
  , ⟨.zevachim, 7, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 17, 24, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 32, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 46, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 99, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 99, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 164, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 174, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 195, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 203, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 208, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 208, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 214, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 218, 27, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 235, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 238, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 238, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.zevachim, 27, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 28, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 67, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 71, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 168, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 189, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 220, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.zevachim, 237, 12, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 29 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Zevachim.tree) = true := by decide +kernel

end Talmud.Faults.Zevachim
