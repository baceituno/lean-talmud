import Talmud.Kernel.Fault
import Talmud.Bavli.BavaBatra

/-! # Kernel-checked faults and open dialectical gaps in Bava Batra (37 items) -/

namespace Talmud.Faults.BavaBatra

def faults : List Fault :=
  [⟨.bavaBatra, 39, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 41, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 105, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 105, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 123, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 131, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 136, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 136, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 136, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 164, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 165, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 175, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 204, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 205, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 205, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 207, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 207, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 263, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 269, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 286, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 290, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 295, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 295, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 296, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 300, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 331, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaBatra, 37, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 90, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 160, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 252, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 252, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 255, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 257, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 263, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 284, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 284, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaBatra, 307, 13, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 37 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.BavaBatra.tree) = true := by decide +kernel

end Talmud.Faults.BavaBatra
