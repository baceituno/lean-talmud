import Talmud.Kernel.Fault
import Talmud.Bavli.Chullin

/-! # Kernel-checked faults and open dialectical gaps in Chullin (38 items) -/

namespace Talmud.Faults.Chullin

def faults : List Fault :=
  [⟨.chullin, 180, 22, .danglingTanakhRef, .provedReference⟩
  , ⟨.chullin, 32, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 45, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 45, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 59, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 59, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 62, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 72, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 88, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 89, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 90, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 103, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 109, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 111, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 119, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 133, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 133, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 136, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 138, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 148, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 183, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 224, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 242, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 254, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 254, 19, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 255, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 255, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 255, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 279, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 279, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.chullin, 8, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 54, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 61, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 85, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 135, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 172, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 261, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.chullin, 265, 10, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 38 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Chullin.tree) = true := by decide +kernel

end Talmud.Faults.Chullin
