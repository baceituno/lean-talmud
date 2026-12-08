import Talmud.Kernel.Fault
import Talmud.Bavli.Berakhot

/-! # Kernel-checked faults and open dialectical gaps in Berakhot (16 items) -/

namespace Talmud.Faults.Berakhot

def faults : List Fault :=
  [⟨.berakhot, 10, 13, .danglingTanakhRef, .provedReference⟩
  , ⟨.berakhot, 115, 5, .danglingTanakhRef, .provedReference⟩
  , ⟨.berakhot, 125, 12, .danglingTanakhRef, .provedReference⟩
  , ⟨.berakhot, 14, 28, .openTeiku, .provedTextMarker⟩
  , ⟨.berakhot, 49, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.berakhot, 83, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.berakhot, 19, 34, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 40, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 45, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 45, 22, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 45, 23, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 66, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 69, 17, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 72, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 72, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.berakhot, 84, 16, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 16 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Berakhot.tree) = true := by decide +kernel

end Talmud.Faults.Berakhot
