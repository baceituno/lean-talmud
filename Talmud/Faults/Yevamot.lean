import Talmud.Kernel.Fault
import Talmud.Bavli.Yevamot

/-! # Kernel-checked faults and open dialectical gaps in Yevamot (27 items) -/

namespace Talmud.Faults.Yevamot

def faults : List Fault :=
  [⟨.yevamot, 232, 17, .danglingTanakhRef, .provedReference⟩
  , ⟨.yevamot, 103, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 103, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 165, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 202, 19, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 225, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 231, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 232, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.yevamot, 26, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 36, 19, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 39, 17, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 40, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 40, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 65, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 70, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 79, 30, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 81, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 100, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 101, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 104, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 104, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 121, 17, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 123, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 142, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 160, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 199, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.yevamot, 219, 11, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 27 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Yevamot.tree) = true := by decide +kernel

end Talmud.Faults.Yevamot
