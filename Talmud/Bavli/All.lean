import Talmud.Bavli.Berakhot
import Talmud.Bavli.Shabbat
import Talmud.Bavli.Eruvin
import Talmud.Bavli.Pesachim
import Talmud.Bavli.RoshHashanah
import Talmud.Bavli.Yoma
import Talmud.Bavli.Sukkah
import Talmud.Bavli.Beitzah
import Talmud.Bavli.Taanit
import Talmud.Bavli.Megillah
import Talmud.Bavli.MoedKatan
import Talmud.Bavli.Chagigah
import Talmud.Bavli.Yevamot
import Talmud.Bavli.Ketubot
import Talmud.Bavli.Nedarim
import Talmud.Bavli.Nazir
import Talmud.Bavli.Sotah
import Talmud.Bavli.Gittin
import Talmud.Bavli.Kiddushin
import Talmud.Bavli.BavaKamma
import Talmud.Bavli.BavaMetzia
import Talmud.Bavli.BavaBatra
import Talmud.Bavli.Sanhedrin
import Talmud.Bavli.Makkot
import Talmud.Bavli.Shevuot
import Talmud.Bavli.AvodahZarah
import Talmud.Bavli.Horayot
import Talmud.Bavli.Zevachim
import Talmud.Bavli.Menachot
import Talmud.Bavli.Chullin
import Talmud.Bavli.Bekhorot
import Talmud.Bavli.Arakhin
import Talmud.Bavli.Temurah
import Talmud.Bavli.Keritot
import Talmud.Bavli.Meilah
import Talmud.Bavli.Tamid
import Talmud.Bavli.Niddah

/-! # Global index across all 37 tractates of the Babylonian Talmud -/

namespace Talmud.Bavli

def treeOf : Tractate → NatTree
  | .berakhot => Berakhot.tree
  | .shabbat => Shabbat.tree
  | .eruvin => Eruvin.tree
  | .pesachim => Pesachim.tree
  | .roshHashanah => RoshHashanah.tree
  | .yoma => Yoma.tree
  | .sukkah => Sukkah.tree
  | .beitzah => Beitzah.tree
  | .taanit => Taanit.tree
  | .megillah => Megillah.tree
  | .moedKatan => MoedKatan.tree
  | .chagigah => Chagigah.tree
  | .yevamot => Yevamot.tree
  | .ketubot => Ketubot.tree
  | .nedarim => Nedarim.tree
  | .nazir => Nazir.tree
  | .sotah => Sotah.tree
  | .gittin => Gittin.tree
  | .kiddushin => Kiddushin.tree
  | .bavaKamma => BavaKamma.tree
  | .bavaMetzia => BavaMetzia.tree
  | .bavaBatra => BavaBatra.tree
  | .sanhedrin => Sanhedrin.tree
  | .makkot => Makkot.tree
  | .shevuot => Shevuot.tree
  | .avodahZarah => AvodahZarah.tree
  | .horayot => Horayot.tree
  | .zevachim => Zevachim.tree
  | .menachot => Menachot.tree
  | .chullin => Chullin.tree
  | .bekhorot => Bekhorot.tree
  | .arakhin => Arakhin.tree
  | .temurah => Temurah.tree
  | .keritot => Keritot.tree
  | .meilah => Meilah.tree
  | .tamid => Tamid.tree
  | .niddah => Niddah.tree

def shapeOf : Tractate → TractateShape
  | .berakhot => Berakhot.shape
  | .shabbat => Shabbat.shape
  | .eruvin => Eruvin.shape
  | .pesachim => Pesachim.shape
  | .roshHashanah => RoshHashanah.shape
  | .yoma => Yoma.shape
  | .sukkah => Sukkah.shape
  | .beitzah => Beitzah.shape
  | .taanit => Taanit.shape
  | .megillah => Megillah.shape
  | .moedKatan => MoedKatan.shape
  | .chagigah => Chagigah.shape
  | .yevamot => Yevamot.shape
  | .ketubot => Ketubot.shape
  | .nedarim => Nedarim.shape
  | .nazir => Nazir.shape
  | .sotah => Sotah.shape
  | .gittin => Gittin.shape
  | .kiddushin => Kiddushin.shape
  | .bavaKamma => BavaKamma.shape
  | .bavaMetzia => BavaMetzia.shape
  | .bavaBatra => BavaBatra.shape
  | .sanhedrin => Sanhedrin.shape
  | .makkot => Makkot.shape
  | .shevuot => Shevuot.shape
  | .avodahZarah => AvodahZarah.shape
  | .horayot => Horayot.shape
  | .zevachim => Zevachim.shape
  | .menachot => Menachot.shape
  | .chullin => Chullin.shape
  | .bekhorot => Bekhorot.shape
  | .arakhin => Arakhin.shape
  | .temurah => Temurah.shape
  | .keritot => Keritot.shape
  | .meilah => Meilah.shape
  | .tamid => Tamid.shape
  | .niddah => Niddah.shape

theorem all_tractates_consistent : allTractates.all (fun t => (shapeOf t).consistent) = true := by
  decide +kernel

theorem total_bavli_amudim : (allTractates.map (fun t => (shapeOf t).nonEmptyAmudim)).foldl (· + ·) 0 = 5349 := by
  decide +kernel

theorem total_bavli_segments : (allTractates.map (fun t => (shapeOf t).totalSegments)).foldl (· + ·) 0 = 81793 := by
  decide +kernel

theorem total_bavli_words : (allTractates.map (fun t => (shapeOf t).totalWords)).foldl (· + ·) 0 = 1855550 := by
  decide +kernel

end Talmud.Bavli
