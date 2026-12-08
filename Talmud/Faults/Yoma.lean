import Talmud.Kernel.Fault
import Talmud.Bavli.Yoma

/-! # Kernel-checked faults and open dialectical gaps in Yoma (21 items) -/

namespace Talmud.Faults.Yoma

def faults : List Fault :=
  [⟨.yoma, 16, 4, .danglingTanakhRef, .provedReference⟩
  , ⟨.yoma, 92, 10, .danglingTanakhRef, .provedReference⟩
  , ⟨.yoma, 43, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 60, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 93, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 93, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 93, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 94, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 94, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 94, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 95, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 96, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.yoma, 11, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 18, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 21, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 36, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 80, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 83, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 96, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 106, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yoma, 173, 10, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 21 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Yoma.tree) = true := by decide +kernel

end Talmud.Faults.Yoma
