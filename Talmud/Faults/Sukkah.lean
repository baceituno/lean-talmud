import Talmud.Kernel.Fault
import Talmud.Bavli.Sukkah

/-! # Kernel-checked faults and open dialectical gaps in Sukkah (17 items) -/

namespace Talmud.Faults.Sukkah

def faults : List Fault :=
  [⟨.sukkah, 104, 3, .danglingTanakhRef, .provedReference⟩
  , ⟨.sukkah, 7, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.sukkah, 64, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.sukkah, 105, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.sukkah, 7, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 21, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 21, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 28, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 61, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 85, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 100, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 100, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 100, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 108, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 108, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 110, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sukkah, 111, 3, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 17 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Sukkah.tree) = true := by decide +kernel

end Talmud.Faults.Sukkah
