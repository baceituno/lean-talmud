import Talmud.Kernel.Fault
import Talmud.Bavli.BavaMetzia

/-! # Kernel-checked faults and open dialectical gaps in Bava Metzia (34 items) -/

namespace Talmud.Faults.BavaMetzia

def faults : List Fault :=
  [⟨.bavaMetzia, 54, 18, .danglingTanakhRef, .provedReference⟩
  , ⟨.bavaMetzia, 116, 1, .danglingTanakhRef, .provedReference⟩
  , ⟨.bavaMetzia, 40, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 59, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 67, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 84, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 86, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 112, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 154, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 181, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 195, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 209, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 210, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 232, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 236, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaMetzia, 23, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 25, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 25, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 26, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 26, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 30, 16, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 30, 17, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 43, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 43, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 44, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 56, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 66, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 68, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 94, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 189, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 193, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 212, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 220, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaMetzia, 231, 7, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 34 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.BavaMetzia.tree) = true := by decide +kernel

end Talmud.Faults.BavaMetzia
