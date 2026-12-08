import Talmud.Kernel.Fault
import Talmud.Bavli.BavaKamma

/-! # Kernel-checked faults and open dialectical gaps in Bava Kamma (40 items) -/

namespace Talmud.Faults.BavaKamma

def faults : List Fault :=
  [⟨.bavaKamma, 46, 3, .danglingTanakhRef, .provedReference⟩
  , ⟨.bavaKamma, 231, 14, .danglingTanakhRef, .provedReference⟩
  , ⟨.bavaKamma, 17, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 36, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 36, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 36, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 36, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 37, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 73, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 85, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 101, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 101, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 115, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 122, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 122, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 155, 24, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 155, 25, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 169, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 190, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 214, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 215, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 215, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 215, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 219, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 226, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 237, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.bavaKamma, 26, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 29, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 29, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 29, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 69, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 69, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 87, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 96, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 104, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 111, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 130, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 221, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 221, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.bavaKamma, 221, 10, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 40 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.BavaKamma.tree) = true := by decide +kernel

end Talmud.Faults.BavaKamma
