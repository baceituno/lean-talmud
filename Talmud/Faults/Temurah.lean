import Talmud.Kernel.Fault
import Talmud.Bavli.Temurah

/-! # Kernel-checked faults and open dialectical gaps in Temurah (39 items) -/

namespace Talmud.Faults.Temurah

def faults : List Fault :=
  [⟨.temurah, 4, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 17, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 17, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 17, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 18, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 21, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 21, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 43, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 43, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 43, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 51, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 52, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 57, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.temurah, 8, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 8, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 8, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 8, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 8, 16, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 9, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 9, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 9, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 9, 22, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 10, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 10, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 10, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 10, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 13, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 13, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 13, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 21, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 42, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 45, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 45, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 49, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 57, 22, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 62, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 62, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 64, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.temurah, 64, 17, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 39 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Temurah.tree) = true := by decide +kernel

end Talmud.Faults.Temurah
