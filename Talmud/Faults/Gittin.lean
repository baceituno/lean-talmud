import Talmud.Kernel.Fault
import Talmud.Bavli.Gittin

/-! # Kernel-checked faults and open dialectical gaps in Gittin (19 items) -/

namespace Talmud.Faults.Gittin

def faults : List Fault :=
  [⟨.gittin, 92, 8, .danglingTanakhRef, .provedReference⟩
  , ⟨.gittin, 28, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 30, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 30, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 39, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 63, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 87, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 125, 22, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 164, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 168, 26, .openTeiku, .provedTextMarker⟩
  , ⟨.gittin, 54, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 81, 9, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 81, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 98, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 105, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 115, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 144, 14, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 146, 19, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.gittin, 159, 9, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 19 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Gittin.tree) = true := by decide +kernel

end Talmud.Faults.Gittin
