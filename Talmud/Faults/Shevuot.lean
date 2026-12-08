import Talmud.Kernel.Fault
import Talmud.Bavli.Shevuot

/-! # Kernel-checked faults and open dialectical gaps in Shevuot (15 items) -/

namespace Talmud.Faults.Shevuot

def faults : List Fault :=
  [⟨.shevuot, 27, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 27, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 32, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 32, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 32, 3, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 32, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 43, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 43, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 91, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 93, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.shevuot, 73, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shevuot, 77, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shevuot, 77, 21, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shevuot, 81, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shevuot, 81, 4, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 15 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Shevuot.tree) = true := by decide +kernel

end Talmud.Faults.Shevuot
