import Talmud.Refs.Berakhot
import Talmud.Refs.Shabbat
import Talmud.Refs.Eruvin
import Talmud.Refs.Pesachim
import Talmud.Refs.RoshHashanah
import Talmud.Refs.Yoma
import Talmud.Refs.Sukkah
import Talmud.Refs.Beitzah
import Talmud.Refs.Taanit
import Talmud.Refs.Megillah
import Talmud.Refs.MoedKatan
import Talmud.Refs.Chagigah
import Talmud.Refs.Yevamot
import Talmud.Refs.Ketubot
import Talmud.Refs.Nedarim
import Talmud.Refs.Nazir
import Talmud.Refs.Sotah
import Talmud.Refs.Gittin
import Talmud.Refs.Kiddushin
import Talmud.Refs.BavaKamma
import Talmud.Refs.BavaMetzia
import Talmud.Refs.BavaBatra
import Talmud.Refs.Sanhedrin
import Talmud.Refs.Makkot
import Talmud.Refs.Shevuot
import Talmud.Refs.AvodahZarah
import Talmud.Refs.Horayot
import Talmud.Refs.Zevachim
import Talmud.Refs.Menachot
import Talmud.Refs.Chullin
import Talmud.Refs.Bekhorot
import Talmud.Refs.Arakhin
import Talmud.Refs.Temurah
import Talmud.Refs.Keritot
import Talmud.Refs.Meilah
import Talmud.Refs.Tamid
import Talmud.Refs.Niddah

/-! # Corpus-wide cross-reference totals across all 37 Bavli tractates -/

namespace Talmud.Refs

def verifiedByTractate : Tractate → Nat
  | .berakhot => Berakhot.totalVerified
  | .shabbat => Shabbat.totalVerified
  | .eruvin => Eruvin.totalVerified
  | .pesachim => Pesachim.totalVerified
  | .roshHashanah => RoshHashanah.totalVerified
  | .yoma => Yoma.totalVerified
  | .sukkah => Sukkah.totalVerified
  | .beitzah => Beitzah.totalVerified
  | .taanit => Taanit.totalVerified
  | .megillah => Megillah.totalVerified
  | .moedKatan => MoedKatan.totalVerified
  | .chagigah => Chagigah.totalVerified
  | .yevamot => Yevamot.totalVerified
  | .ketubot => Ketubot.totalVerified
  | .nedarim => Nedarim.totalVerified
  | .nazir => Nazir.totalVerified
  | .sotah => Sotah.totalVerified
  | .gittin => Gittin.totalVerified
  | .kiddushin => Kiddushin.totalVerified
  | .bavaKamma => BavaKamma.totalVerified
  | .bavaMetzia => BavaMetzia.totalVerified
  | .bavaBatra => BavaBatra.totalVerified
  | .sanhedrin => Sanhedrin.totalVerified
  | .makkot => Makkot.totalVerified
  | .shevuot => Shevuot.totalVerified
  | .avodahZarah => AvodahZarah.totalVerified
  | .horayot => Horayot.totalVerified
  | .zevachim => Zevachim.totalVerified
  | .menachot => Menachot.totalVerified
  | .chullin => Chullin.totalVerified
  | .bekhorot => Bekhorot.totalVerified
  | .arakhin => Arakhin.totalVerified
  | .temurah => Temurah.totalVerified
  | .keritot => Keritot.totalVerified
  | .meilah => Meilah.totalVerified
  | .tamid => Tamid.totalVerified
  | .niddah => Niddah.totalVerified

theorem total_verified_refs : (allTractates.map verifiedByTractate).foldl (· + ·) 0 = 55548 := by
  decide +kernel

end Talmud.Refs
