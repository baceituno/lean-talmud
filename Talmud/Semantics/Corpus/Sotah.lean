import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Sotah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 5 | Verified theorems: 15 -/

namespace Talmud.Semantics.Corpus.Sotah

namespace Daf_18a
open Talmud.Semantics.Status

/-- [Sotah 18a:5] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): יש ברירה, או אין ברירה? תיקו -/
theorem sotah_bereirah_split_at_torah_level : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Sotah 18a:5] (kushya, kernel=Status, app_votes=2/3, stmt_votes=1/3): חזר וחלקן, מהו? -/
theorem sotah_bereirah_torah_forces_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s h; cases s <;> first | rfl | exact absurd h (by decide)

end Daf_18a

namespace Daf_26b
open Talmud.Semantics.Deontic

/-- [Sotah 26b:1] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הואיל ואסורה וקיימא, אימא לא -/
theorem sotah_already_forbidden_no_plain_layer : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = false := by decide +kernel

/-- [Sotah 26b:6] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): היכא דקמיתסרא בהא זנות -/
theorem sotah_newly_forbidden_takes_effect : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rYosi Talmud.Semantics.Deontic.Severity.permitted Talmud.Semantics.Deontic.Severity.torahSimple Talmud.Semantics.Deontic.LayerMechanism.plain = true := by decide +kernel

/-- [Sotah 26b:1] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אחד לבעל ואחד לבועל -/
theorem sotah_two_simultaneous_prohibitions_bat_achat : Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.rShimon Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.batAchat = true ∧ Talmud.Semantics.Deontic.prohibitionTakesEffect Talmud.Semantics.Deontic.LayeringShitta.chachamim Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.Severity.torahKaret Talmud.Semantics.Deontic.LayerMechanism.batAchat = true := by decide +kernel

end Daf_26b

namespace Daf_27b
open Talmud.Semantics.TempleAndPurity

/-- [Sotah 27b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): למד על ככר שני שמטמא את השלישי -/
theorem sotah_27b_sheni_makes_shlishi_terumah : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Sotah 27b:6] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): אינו אומר ״טמא״ אלא ״יטמא״, לטמא אחרים -/
theorem sotah_27b_sheni_chullin_vs_terumah : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood ≠ TumahLevel.tahor := by decide +kernel

/-- [Sotah 27b:7] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): עתיד דור אחר לטהר ככר שלישי -/
theorem sotah_27b_shlishi_limit : transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

end Daf_27b

namespace Daf_30a
open Talmud.Semantics.TempleAndPurity

/-- [Sotah 30a:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): דאין שני עושה שלישי בחולין -/
theorem sheni_no_shlishi_in_chullin : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Sotah 30a:1] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אינו דין שעושה רביעי בקודש -/
theorem shlishi_makes_revii_in_kodesh : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Sotah 30a:5] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): לייתיה לרביעי בתרומה, וחמישי בקודש -/
theorem no_fourth_in_terumah_no_fifth_in_kodesh : transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

/-- [Sotah 30a:12] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מטמא אחד, ופוסל אחד בתרומה -/
theorem rishon_terumah_chain : transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah (transmitTumah TumahLevel.rishon PurityTarget.terumahFood) PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

end Daf_30a

namespace Daf_30b
open Talmud.Semantics.TempleAndPurity

/-- [Sotah 30b:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אין שני עושה שלישי בחולין -/
theorem sotah_30b_sheni_no_shlishi_in_chullin : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Sotah 30b:5] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שני עושה שלישי בחולין -/
theorem sotah_30b_shlishi_only_terumah_not_chullin : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood ≠ TumahLevel.shlishi := by decide +kernel

/-- [Sotah 30b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחולין הטבולין לחלה לא כחלה דמו -/
theorem sotah_30b_chullin_not_like_terumah_kodesh : transmitTumah TumahLevel.sheni PurityTarget.chullinFood ≠ transmitTumah TumahLevel.sheni PurityTarget.terumahFood ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood ≠ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood := by decide +kernel

end Daf_30b

end Talmud.Semantics.Corpus.Sotah
