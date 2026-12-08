import Talmud.Kernel.Fault
import Talmud.Bavli.Eruvin

/-! # Kernel-checked faults and open dialectical gaps in Eruvin (20 items) -/

namespace Talmud.Faults.Eruvin

def faults : List Fault :=
  [⟨.eruvin, 62, 7, .danglingTanakhRef, .provedReference⟩
  , ⟨.eruvin, 91, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.eruvin, 178, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.eruvin, 196, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.eruvin, 4, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 18, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 30, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 31, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 31, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 38, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 56, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 58, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 112, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 113, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 133, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 133, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 133, 18, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 143, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 143, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.eruvin, 163, 2, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 20 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Eruvin.tree) = true := by decide +kernel

end Talmud.Faults.Eruvin
