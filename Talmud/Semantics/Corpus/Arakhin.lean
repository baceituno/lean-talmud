import Talmud.Semantics.Status
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Moed

/-! Layer 2 consensus-verified halakhic theorems for Tractate Arakhin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 6 | Verified theorems: 16 -/

namespace Talmud.Semantics.Corpus.Arakhin

namespace Daf_2b
open Talmud.Semantics.Mitzvot

/-- [Arakhin 2b:2] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): מה סופינו לרבות את האשה -/
theorem temurah_includes_woman : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Arakhin 2b:4] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בסוכה -/
theorem sukkah_torah_scope_man_woman_minor : mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false ∧ mitzvahObligates { polarity := .positive, domain := .shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := .none } { isAdult := false, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Arakhin 2b:8] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בראייה -/
theorem reiyah_requires_temple_and_excludes_woman : mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false ∧ mitzvahObligates { polarity := .positive, domain := .templeAndSacrifice, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := true, kohanimOnly := false, penalty := .none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

end Daf_2b

namespace Daf_3a
open Talmud.Semantics.Mitzvot

/-- [Arakhin 3a:1] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): נשים חייבות במקרא מגילה -/
theorem megillah_women_obligated_via_same_miracle : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = false := by decide +kernel

/-- [Arakhin 3a:7] (terutz, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): למעוטי קטן מכרת -/
theorem minor_not_obligated_in_karet_negative_mitzvah : ∀ s : ObligationSubject, s.isAdult = false → mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.purity, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.karet } s = false := by intro s h; simp [mitzvahObligates, h]

/-- [Arakhin 3a:10] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): אשה מנין -/
theorem woman_obligated_in_negative_purity_mitzvah : mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.purity, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.karet } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := false } = true := by decide +kernel

end Daf_3a

namespace Daf_3b
open Talmud.Semantics.Mitzvot

/-- [Arakhin 3b:4] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בסוכה, כהנים לוים וישראלים -/
theorem sukkah_kohen_obligated : ∀ k l t : Bool, mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := k, inLandOfIsrael := l, templeStanding := t } : ObligationSubject) = true := by decide +kernel

/-- [Arakhin 3b:7] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בציצית, כהנים לוים וישראלים -/
theorem tzitzit_kohen_same_as_yisrael : ∀ w l t : Bool, mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := w, isKohen := true, inLandOfIsrael := l, templeStanding := t } : ObligationSubject) = mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.familyAndPersonal, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := w, isKohen := false, inLandOfIsrael := l, templeStanding := t } : ObligationSubject) := by decide +kernel

/-- [Arakhin 3b:15] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בתקיעת שופר, כהנים לוים וישראלים -/
theorem shofar_kohen_and_yisrael_obligated : ∀ l t : Bool, mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := true, inLandOfIsrael := l, templeStanding := t } : ObligationSubject) = true ∧ mitzvahObligates ({ polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } : MitzvahSpec) ({ isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := l, templeStanding := t } : ObligationSubject) = true := by decide +kernel

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.Mitzvot

/-- [Arakhin 4a:2] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבים במקרא מגילה, כהנים לוים וישראלים -/
theorem megillah_all_obligated : ∀ k : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := true, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := k, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Arakhin 4a:3] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל חייבין בזימון, כהנים לוים וישראלים -/
theorem zimun_all_obligated : ∀ k : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.prayerAndBlessings, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := k, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Arakhin 4a:7] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הכל מעריכין, כהנים לוים וישראלים -/
theorem erkhin_all_obligated : ∀ k : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.templeAndSacrifice, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := k, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

end Daf_4a

namespace Daf_10b
open Talmud.Semantics.Moed

/-- [Arakhin 10b:4] (kushya, kernel=Moed, app_votes=2/3, stmt_votes=1/3): ראש השנה ויום הכיפורים, דאיקרו ״מועד״, ואיקדוש בעשיית מלאכה -/
theorem arakhin_10b_rh_yk_melacha_sanctified : isBiblicalYomTovOrFast Festival.roshHashanah = true ∧ isBiblicalYomTovOrFast Festival.yomKippur = true ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.yomKippur YomTovAct.buildingOrWriting = false ∧ yomTovActPermitted YomTovShitta.beitShammai Festival.yomKippur YomTovAct.buildingOrWriting = false := by decide +kernel

/-- [Arakhin 10b:6] (kushya, kernel=Moed, app_votes=2/3, stmt_votes=1/3): והא חנוכה דלא הכי ולא הכי, וקאמר -/
theorem arakhin_10b_chanukah_purim_no_biblical_melacha_ban : isBiblicalYomTovOrFast Festival.chanukah = false ∧ isBiblicalYomTovOrFast Festival.purim = false ∧ yomTovActPermitted YomTovShitta.beitHillel Festival.chanukah YomTovAct.buildingOrWriting = true := by decide +kernel

end Daf_10b

namespace Daf_23a
open Talmud.Semantics.Status

/-- [Arakhin 23a:5] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): יש לו הפרה, ומר סבר: אין לו הפרה -/
theorem arakhin_23a_hafarah_vs_none : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Arakhin 23a:7] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): נדר שהודר ברבים יש לו הפרה, על דעת רבים אין לו הפרה -/
theorem arakhin_23a_hafarah_prospective_only : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

end Daf_23a

end Talmud.Semantics.Corpus.Arakhin
