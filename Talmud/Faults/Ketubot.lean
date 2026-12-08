import Talmud.Kernel.Fault
import Talmud.Bavli.Ketubot

/-! # Kernel-checked faults and open dialectical gaps in Ketubot (31 items) -/

namespace Talmud.Faults.Ketubot

def faults : List Fault :=
  [⟨.ketubot, 220, 9, .danglingTanakhRef, .provedReference⟩
  , ⟨.ketubot, 222, 8, .danglingTanakhRef, .provedReference⟩
  , ⟨.ketubot, 76, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 105, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 105, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 106, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 106, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 106, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 110, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 130, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 131, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 158, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 173, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 204, 18, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 206, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.ketubot, 25, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 81, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 81, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 84, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 95, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 113, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 134, 12, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 144, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 145, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 177, 19, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 178, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 185, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 187, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 201, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 215, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.ketubot, 215, 11, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 31 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Ketubot.tree) = true := by decide +kernel

end Talmud.Faults.Ketubot
