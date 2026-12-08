import Talmud.Faults.Berakhot
import Talmud.Faults.Shabbat
import Talmud.Faults.Eruvin
import Talmud.Faults.Pesachim
import Talmud.Faults.RoshHashanah
import Talmud.Faults.Yoma
import Talmud.Faults.Sukkah
import Talmud.Faults.Beitzah
import Talmud.Faults.Taanit
import Talmud.Faults.Megillah
import Talmud.Faults.MoedKatan
import Talmud.Faults.Chagigah
import Talmud.Faults.Yevamot
import Talmud.Faults.Ketubot
import Talmud.Faults.Nedarim
import Talmud.Faults.Nazir
import Talmud.Faults.Sotah
import Talmud.Faults.Gittin
import Talmud.Faults.Kiddushin
import Talmud.Faults.BavaKamma
import Talmud.Faults.BavaMetzia
import Talmud.Faults.BavaBatra
import Talmud.Faults.Sanhedrin
import Talmud.Faults.Makkot
import Talmud.Faults.Shevuot
import Talmud.Faults.AvodahZarah
import Talmud.Faults.Horayot
import Talmud.Faults.Zevachim
import Talmud.Faults.Menachot
import Talmud.Faults.Chullin
import Talmud.Faults.Bekhorot
import Talmud.Faults.Arakhin
import Talmud.Faults.Temurah
import Talmud.Faults.Keritot
import Talmud.Faults.Meilah
import Talmud.Faults.Tamid
import Talmud.Faults.Niddah

/-! # Corpus-wide faults and open dialectical gaps across all 37 Bavli tractates -/

namespace Talmud.Faults

def faultsOf : Tractate → List Fault
  | .berakhot => Berakhot.faults
  | .shabbat => Shabbat.faults
  | .eruvin => Eruvin.faults
  | .pesachim => Pesachim.faults
  | .roshHashanah => RoshHashanah.faults
  | .yoma => Yoma.faults
  | .sukkah => Sukkah.faults
  | .beitzah => Beitzah.faults
  | .taanit => Taanit.faults
  | .megillah => Megillah.faults
  | .moedKatan => MoedKatan.faults
  | .chagigah => Chagigah.faults
  | .yevamot => Yevamot.faults
  | .ketubot => Ketubot.faults
  | .nedarim => Nedarim.faults
  | .nazir => Nazir.faults
  | .sotah => Sotah.faults
  | .gittin => Gittin.faults
  | .kiddushin => Kiddushin.faults
  | .bavaKamma => BavaKamma.faults
  | .bavaMetzia => BavaMetzia.faults
  | .bavaBatra => BavaBatra.faults
  | .sanhedrin => Sanhedrin.faults
  | .makkot => Makkot.faults
  | .shevuot => Shevuot.faults
  | .avodahZarah => AvodahZarah.faults
  | .horayot => Horayot.faults
  | .zevachim => Zevachim.faults
  | .menachot => Menachot.faults
  | .chullin => Chullin.faults
  | .bekhorot => Bekhorot.faults
  | .arakhin => Arakhin.faults
  | .temurah => Temurah.faults
  | .keritot => Keritot.faults
  | .meilah => Meilah.faults
  | .tamid => Tamid.faults
  | .niddah => Niddah.faults

theorem total_faults : (allTractates.map (fun t => (faultsOf t).length)).foldl (· + ·) 0 = 681 := by
  decide +kernel

end Talmud.Faults
