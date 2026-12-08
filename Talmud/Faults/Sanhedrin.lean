import Talmud.Kernel.Fault
import Talmud.Bavli.Sanhedrin

/-! # Kernel-checked faults and open dialectical gaps in Sanhedrin (16 items) -/

namespace Talmud.Faults.Sanhedrin

def faults : List Fault :=
  [⟨.sanhedrin, 13, 12, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 115, 25, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 205, 12, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 208, 6, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 183, 1, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 213, 2, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 215, 3, .danglingTanakhRef, .provedReference⟩
  , ⟨.sanhedrin, 21, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.sanhedrin, 169, 21, .openTeiku, .provedTextMarker⟩
  , ⟨.sanhedrin, 189, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.sanhedrin, 222, 15, .openTeiku, .provedTextMarker⟩
  , ⟨.sanhedrin, 222, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.sanhedrin, 52, 13, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sanhedrin, 61, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sanhedrin, 164, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.sanhedrin, 175, 2, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 16 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Sanhedrin.tree) = true := by decide +kernel

end Talmud.Faults.Sanhedrin
