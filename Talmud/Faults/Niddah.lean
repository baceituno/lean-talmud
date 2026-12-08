import Talmud.Kernel.Fault
import Talmud.Bavli.Niddah

/-! # Kernel-checked faults and open dialectical gaps in Niddah (23 items) -/

namespace Talmud.Faults.Niddah

def faults : List Fault :=
  [⟨.niddah, 128, 9, .danglingTanakhRef, .provedReference⟩
  , ⟨.niddah, 37, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 38, 25, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 43, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 48, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 67, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 84, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 84, 19, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 85, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 124, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.niddah, 35, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 35, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 52, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 56, 25, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 57, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 73, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 73, 18, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 76, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 90, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 126, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 135, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 135, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.niddah, 135, 6, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 23 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Niddah.tree) = true := by decide +kernel

end Talmud.Faults.Niddah
