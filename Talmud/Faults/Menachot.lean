import Talmud.Kernel.Fault
import Talmud.Bavli.Menachot

/-! # Kernel-checked faults and open dialectical gaps in Menachot (36 items) -/

namespace Talmud.Faults.Menachot

def faults : List Fault :=
  [⟨.menachot, 20, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 20, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 20, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 20, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 44, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 46, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 51, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 51, 19, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 52, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 61, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 75, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 90, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 91, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 112, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 112, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 118, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 136, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 136, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 136, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 137, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 150, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 153, 24, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 169, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 169, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 169, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 170, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 172, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 207, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.menachot, 8, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 16, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 17, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 50, 16, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 51, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 51, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 107, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.menachot, 166, 13, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 36 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Menachot.tree) = true := by decide +kernel

end Talmud.Faults.Menachot
