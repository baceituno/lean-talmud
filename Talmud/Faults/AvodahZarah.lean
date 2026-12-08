import Talmud.Kernel.Fault
import Talmud.Bavli.AvodahZarah

/-! # Kernel-checked faults and open dialectical gaps in Avodah Zarah (19 items) -/

namespace Talmud.Faults.AvodahZarah

def faults : List Fault :=
  [⟨.avodahZarah, 32, 2, .danglingTanakhRef, .provedReference⟩
  , ⟨.avodahZarah, 35, 14, .danglingTanakhRef, .provedReference⟩
  , ⟨.avodahZarah, 35, 15, .danglingTanakhRef, .provedReference⟩
  , ⟨.avodahZarah, 100, 22, .danglingTanakhRef, .provedReference⟩
  , ⟨.avodahZarah, 27, 5, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 80, 9, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 90, 20, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 92, 12, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 92, 17, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 102, 22, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 103, 1, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 124, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 134, 7, .openTeiku, .provedTextMarker⟩
  , ⟨.avodahZarah, 31, 2, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.avodahZarah, 31, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.avodahZarah, 31, 7, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.avodahZarah, 47, 11, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.avodahZarah, 114, 6, .decisiveTeyuvta, .provedTextMarker⟩
  , ⟨.avodahZarah, 134, 5, .decisiveTeyuvta, .provedTextMarker⟩]

theorem fault_count : faults.length = 19 := by decide +kernel

theorem all_faults_loc_ok : faults.all (Fault.locOk Talmud.Bavli.AvodahZarah.tree) = true := by decide +kernel

end Talmud.Faults.AvodahZarah
