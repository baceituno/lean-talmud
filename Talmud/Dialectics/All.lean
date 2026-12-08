import Talmud.Dialectics.Berakhot
import Talmud.Dialectics.Shabbat
import Talmud.Dialectics.Eruvin
import Talmud.Dialectics.Pesachim
import Talmud.Dialectics.RoshHashanah
import Talmud.Dialectics.Yoma
import Talmud.Dialectics.Sukkah
import Talmud.Dialectics.Beitzah
import Talmud.Dialectics.Taanit
import Talmud.Dialectics.Megillah
import Talmud.Dialectics.MoedKatan
import Talmud.Dialectics.Chagigah
import Talmud.Dialectics.Yevamot
import Talmud.Dialectics.Ketubot
import Talmud.Dialectics.Nedarim
import Talmud.Dialectics.Nazir
import Talmud.Dialectics.Sotah
import Talmud.Dialectics.Gittin
import Talmud.Dialectics.Kiddushin
import Talmud.Dialectics.BavaKamma
import Talmud.Dialectics.BavaMetzia
import Talmud.Dialectics.BavaBatra
import Talmud.Dialectics.Sanhedrin
import Talmud.Dialectics.Makkot
import Talmud.Dialectics.Shevuot
import Talmud.Dialectics.AvodahZarah
import Talmud.Dialectics.Horayot
import Talmud.Dialectics.Zevachim
import Talmud.Dialectics.Menachot
import Talmud.Dialectics.Chullin
import Talmud.Dialectics.Bekhorot
import Talmud.Dialectics.Arakhin
import Talmud.Dialectics.Temurah
import Talmud.Dialectics.Keritot
import Talmud.Dialectics.Meilah
import Talmud.Dialectics.Tamid
import Talmud.Dialectics.Niddah

/-! # Corpus-wide dialectical totals across all 37 Bavli tractates -/

namespace Talmud.Dialectics

def summaryOf : Tractate → DialecticsSummary
  | .berakhot => Berakhot.summary
  | .shabbat => Shabbat.summary
  | .eruvin => Eruvin.summary
  | .pesachim => Pesachim.summary
  | .roshHashanah => RoshHashanah.summary
  | .yoma => Yoma.summary
  | .sukkah => Sukkah.summary
  | .beitzah => Beitzah.summary
  | .taanit => Taanit.summary
  | .megillah => Megillah.summary
  | .moedKatan => MoedKatan.summary
  | .chagigah => Chagigah.summary
  | .yevamot => Yevamot.summary
  | .ketubot => Ketubot.summary
  | .nedarim => Nedarim.summary
  | .nazir => Nazir.summary
  | .sotah => Sotah.summary
  | .gittin => Gittin.summary
  | .kiddushin => Kiddushin.summary
  | .bavaKamma => BavaKamma.summary
  | .bavaMetzia => BavaMetzia.summary
  | .bavaBatra => BavaBatra.summary
  | .sanhedrin => Sanhedrin.summary
  | .makkot => Makkot.summary
  | .shevuot => Shevuot.summary
  | .avodahZarah => AvodahZarah.summary
  | .horayot => Horayot.summary
  | .zevachim => Zevachim.summary
  | .menachot => Menachot.summary
  | .chullin => Chullin.summary
  | .bekhorot => Bekhorot.summary
  | .arakhin => Arakhin.summary
  | .temurah => Temurah.summary
  | .keritot => Keritot.summary
  | .meilah => Meilah.summary
  | .tamid => Tamid.summary
  | .niddah => Niddah.summary

theorem total_teiku : (allTractates.map (fun t => (summaryOf t).teiku)).foldl (· + ·) 0 = 318 := by decide +kernel
theorem total_teyuvta : (allTractates.map (fun t => (summaryOf t).teyuvta)).foldl (· + ·) 0 = 308 := by decide +kernel
theorem total_kushya : (allTractates.map (fun t => (summaryOf t).kushya)).foldl (· + ·) 0 = 3572 := by decide +kernel
theorem total_terutz : (allTractates.map (fun t => (summaryOf t).terutz)).foldl (· + ·) 0 = 1556 := by decide +kernel
theorem total_beraita : (allTractates.map (fun t => (summaryOf t).beraita)).foldl (· + ·) 0 = 3656 := by decide +kernel

end Talmud.Dialectics
