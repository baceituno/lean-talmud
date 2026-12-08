import Talmud.Kernel.Fault
import Talmud.Bavli.Shabbat

/-! # Kernel-checked faults and open dialectical gaps in Shabbat (42 items) -/

namespace Talmud.Faults.Shabbat

def faults : List Fault :=
  [⟨.shabbat, 8, 16, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 9, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 75, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 90, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 97, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 102, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 121, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 129, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 131, 20, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 153, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 153, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 158, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 159, 8, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 165, 2, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 171, 4, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 180, 6, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 197, 13, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 198, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 221, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 257, 10, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 257, 11, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 304, 14, .openTeiku, .provedTextMarker⟩
  , ⟨.shabbat, 15, 15, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 17, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 39, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 43, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 57, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 78, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 78, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 84, 10, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 99, 18, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 100, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 109, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 137, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 137, 5, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 162, 3, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 228, 4, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 228, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 229, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 282, 8, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 309, 1, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.shabbat, 309, 7, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 42 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.Shabbat.tree) = true := by decide +kernel

end Talmud.Faults.Shabbat
