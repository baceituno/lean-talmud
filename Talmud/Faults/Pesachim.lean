import Talmud.Kernel.Fault
import Talmud.Bavli.Pesachim

/-! # Kernel-checked faults and open dialectical gaps in Pesachim (23 items) -/

namespace Talmud.Faults.Pesachim

def faults : List Fault :=
  [⟨.pesachim, 190, 22, .danglingTanakhRef, .provedReference⟩
  , ⟨.pesachim, 19, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 19, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 89, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 95, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 168, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 171, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 232, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.pesachim, 51, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 59, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 63, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 73, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 177, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 186, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 187, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 192, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 201, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.pesachim, 202, 4, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 23 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Pesachim.tree) = true := by decide +kernel

end Talmud.Faults.Pesachim
