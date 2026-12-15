import Talmud.Semantics.Status
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Moed
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Chagigah.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 11 | Verified theorems: 32 -/

namespace Talmud.Semantics.Corpus.Chagigah

namespace Daf_2a
open Talmud.Semantics.Mitzvot

/-- [Chagigah 2a:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): וטומטום ואנדרוגינוס, ונשים -/
theorem reiyah_woman_exempt : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

/-- [Chagigah 2a:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): חוץ מחרש שוטה וקטן -/
theorem reiyah_minor_exempt : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

/-- [Chagigah 2a:1] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בראייה -/
theorem reiyah_adult_man_requires_temple : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

end Daf_2a

namespace Daf_4a
open Talmud.Semantics.Mitzvot

/-- [Chagigah 4a:4] (kushya, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מצות עשה שהזמן גרמא הוא, וכל מצות עשה שהזמן גרמא נשים פטורות -/
theorem women_exempt_timebound_positive : mitzvahObligates ⟨MitzvahPolarity.positive, MitzvahDomain.shabbatAndMoed, true, false, false, false, false, PenaltyGrade.none⟩ ⟨true, true, false, true, true⟩ = false := by decide +kernel

/-- [Chagigah 4a:5] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מה להלן נשים חייבות, אף כאן נשים חייבות -/
theorem women_included_when_explicit : mitzvahObligates ⟨MitzvahPolarity.positive, MitzvahDomain.shabbatAndMoed, true, true, false, false, false, PenaltyGrade.none⟩ ⟨true, true, false, true, true⟩ = true := by decide +kernel

/-- [Chagigah 4a:8] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=2/3): חוץ מחרש שוטה וקטן -/
theorem minor_exempt_from_torah_obligation : ∀ (m : MitzvahSpec) (s : ObligationSubject), s.isAdult = false → mitzvahObligates m s = false := by intro m s h; simp [mitzvahObligates, h]

end Daf_4a

namespace Daf_10a
open Talmud.Semantics.Status

/-- [Chagigah 10a:4] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): היתר נדרים — פורחין באויר -/
theorem hatarat_nedarim_uproots_vow_vs_none : violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Chagigah 10a:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הוא אינו מוחל, אבל אחרים מוחלין לו -/
theorem shmuel_others_annul_for_him : ∀ c a : Nat, violatesVow CancelMode.none c a = true ∧ violatesVow CancelMode.hatarah c a = false := by intro c a; exact ⟨rfl, rfl⟩

end Daf_10a

namespace Daf_18a
open Talmud.Semantics.Moed

/-- [Chagigah 18a:2] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=2/3): קצירה ביום טוב מי שרי -/
theorem shavuot_reaping_forbidden_both_shittot : ∀ s : YomTovShitta, yomTovActPermitted s Festival.shavuot YomTovAct.buildingOrWriting = false := by intro s; cases s <;> rfl

/-- [Chagigah 18a:3] (kushya, kernel=Moed, app_votes=3/3, stmt_votes=1/3): מלאכה ביום טוב מי שרי -/
theorem sukkot_melacha_forbidden_both_shittot : ∀ s : YomTovShitta, yomTovActPermitted s Festival.sukkot YomTovAct.buildingOrWriting = false := by intro s; cases s <;> rfl

/-- [Chagigah 18a:2] (memra, kernel=Moed, app_votes=3/3, stmt_votes=1/3): הוי אומר זה עצרת -/
theorem atzeret_is_biblical_yomtov_with_ochel_nefesh : isBiblicalYomTovOrFast Festival.shavuot = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.shavuot YomTovAct.foodPrepOchelNefesh = true ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.shavuot YomTovAct.buildingOrWriting = false := by decide +kernel

end Daf_18a

namespace Daf_19b
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 19b:2] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דשני להו בין חולין למעשר -/
theorem chagigah_19b_chullin_terumah_differ_at_sheni : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Chagigah 19b:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): בגדי פרושין, מדרס לאוכלי תרומה -/
theorem chagigah_19b_kodesh_stricter_than_terumah_at_shlishi : transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

/-- [Chagigah 19b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חולין שנעשו על טהרת הקודש — כקודש דמו -/
theorem chagigah_19b_chullin_vs_kodesh_shlishi_gap : transmitTumah TumahLevel.shlishi PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.chullinFood ≠ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood := by decide +kernel

end Daf_19b

namespace Daf_20a
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 20a:2] (machloket, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הרי הן כחולין, רבי אלעזר ברבי צדוק אומר: הרי הן כתרומה -/
theorem chullin_vs_terumah_reach : transmitTumah .sheni .chullinFood = .tahor ∧ transmitTumah .sheni .terumahFood = .shlishi ∧ transmitTumah .shlishi .terumahFood = .tahor ∧ transmitTumah .shlishi .kodeshFood = .revii := by decide +kernel

/-- [Chagigah 20a:4] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): חולין שנעשו על טהרת קודש כקודש דמו -/
theorem chullin_not_identical_to_kodesh : transmitTumah .shlishi .chullinFood ≠ transmitTumah .shlishi .kodeshFood ∧ transmitTumah .sheni .chullinFood ≠ transmitTumah .sheni .kodeshFood := by decide +kernel

/-- [Chagigah 20a:11] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אין כלי מטמא כלי -/
theorem vessel_does_not_defile_vessel : transmitTumah .rishon .personOrVessel = .tahor ∧ transmitTumah .sheni .personOrVessel = .tahor ∧ transmitTumah .av .personOrVessel = .rishon := by decide +kernel

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 20b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הרביעי בקדש פסול -/
theorem kodesh_fourth_degree_disqualified : transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.revii PurityTarget.kodeshFood = TumahLevel.tahor := by decide +kernel

/-- [Chagigah 20b:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): והשלישי בתרומה -/
theorem terumah_stops_at_third_degree : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood ≠ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood := by decide +kernel

/-- [Chagigah 20b:7] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): חומר בקדש מבתרומה -/
theorem kodesh_stricter_than_terumah : (∀ s ∈ [TumahLevel.aviAvot, TumahLevel.av, TumahLevel.rishon, TumahLevel.sheni, TumahLevel.shlishi, TumahLevel.revii, TumahLevel.tahor], transmitTumah s PurityTarget.terumahFood ≠ TumahLevel.tahor → transmitTumah s PurityTarget.kodeshFood ≠ TumahLevel.tahor) ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood ≠ TumahLevel.tahor := by decide +kernel

end Daf_20b

namespace Daf_23a
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 23a:1] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): הנושא את המדרס — נושא את התרומה, אבל לא את הקדש -/
theorem midras_terumah_kodesh_distinction : transmitTumah .av .personOrVessel = .rishon ∧ transmitTumah .shlishi .terumahFood = .tahor ∧ transmitTumah .shlishi .kodeshFood = .revii := by decide +kernel

/-- [Chagigah 23a:14] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מטמאין היו את הכהן השורף את הפרה -/
theorem priest_burning_heifer_made_impure : transmitTumah .aviAvot .personOrVessel = .av ∧ transmitTumah .av .personOrVessel = .rishon ∧ transmitTumah .rishon .personOrVessel = .tahor := by decide +kernel

/-- [Chagigah 23a:4] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ונמצא כזית מת תחוב בקרקעיתה של ספינה -/
theorem corpse_in_boat_transmission_chain : transmitTumah .aviAvot .personOrVessel = .av ∧ transmitTumah .aviAvot .terumahFood = .av ∧ transmitTumah .sheni .chullinFood = .tahor := by decide +kernel

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 23b:1] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): עשאוה כטמא שרץ -/
theorem sheretz_level_person_vessel : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

/-- [Chagigah 23b:2] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): עשאוה כטמא מת -/
theorem corpse_level_person_vessel : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av ∧ transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel ≠ TumahLevel.rishon := by decide +kernel

/-- [Chagigah 23b:7] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): הכלי מצרף מה שבתוכו לקדש, אבל לא לתרומה -/
theorem kodesh_vs_terumah_shlishi : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

end Daf_23b

namespace Daf_24b
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 24b:4] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ואין שני עושה שני בחולין -/
theorem chagigah_24b_sheni_not_make_sheni_in_chullin : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Chagigah 24b:6] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): דלמא לא שני עביד ולא שלישי -/
theorem chagigah_24b_chullin_neither_sheni_nor_shlishi_but_terumah_shlishi : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Chagigah 24b:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): יד נגובה מטמא את חבירתה לטמא בקדש, אבל לא לתרומה -/
theorem chagigah_24b_kodesh_extends_one_degree_beyond_terumah : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

end Daf_24b

namespace Daf_26a
open Talmud.Semantics.TempleAndPurity

/-- [Chagigah 26a:4] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): לגין טמאין טומאת שבעה -/
theorem vessel_from_corpse_becomes_av : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.av ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.personOrVessel = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Chagigah 26a:5] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ובשעת הרגל אף על התרומה -/
theorem terumah_stricter_than_chullin : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.terumahFood = Talmud.Semantics.TempleAndPurity.TumahLevel.shlishi ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Chagigah 26a:9] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ובירושלים נאמנין על הקודש -/
theorem kodesh_stricter_than_terumah : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.shlishi Talmud.Semantics.TempleAndPurity.PurityTarget.kodeshFood = Talmud.Semantics.TempleAndPurity.TumahLevel.revii ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.shlishi Talmud.Semantics.TempleAndPurity.PurityTarget.terumahFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

end Daf_26a

end Talmud.Semantics.Corpus.Chagigah
