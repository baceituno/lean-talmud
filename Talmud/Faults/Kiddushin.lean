import Talmud.Kernel.Fault
import Talmud.Bavli.Kiddushin

/-! # Kernel-checked faults and open dialectical gaps in Kiddushin (22 items) -/

namespace Talmud.Faults.Kiddushin

def faults : List Fault :=
  [⟨.kiddushin, 58, 11, .danglingTanakhRef, .provedReference⟩
  , ⟨.kiddushin, 139, 13, .danglingTanakhRef, .provedReference⟩
  , ⟨.kiddushin, 159, 11, .danglingTanakhRef, .provedReference⟩
  , ⟨.kiddushin, 10, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 13, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 13, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 13, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 13, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 15, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 15, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 42, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.kiddushin, 31, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 86, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 86, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 100, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 101, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 102, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 117, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 119, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 124, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 125, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.kiddushin, 161, 9, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 22 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Kiddushin.tree) = true := by decide +kernel

end Talmud.Faults.Kiddushin
