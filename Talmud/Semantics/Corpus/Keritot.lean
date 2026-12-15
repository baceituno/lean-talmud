import Talmud.Semantics.Deontic
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Kashrut

/-! Layer 2 consensus-verified halakhic theorems for Tractate Keritot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 8 | Verified theorems: 26 -/

namespace Talmud.Semantics.Corpus.Keritot

namespace Daf_2a
open Talmud.Semantics.Mitzvot

/-- [Keritot 2a:3] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): והפסח והמילה מצות עשה -/
theorem pesach_positive_karet_obligates_woman : mitzvahObligates (MitzvahSpec.mk .positive .shabbatAndMoed true true false false false .karet) (ObligationSubject.mk true true false true false) = true ∧ (MitzvahSpec.mk .positive .shabbatAndMoed true true false false false .karet).penalty.rank = 3 := by decide +kernel

/-- [Keritot 2a:4] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): על אלו חייבין על זדונו כרת -/
theorem karet_between_lashes_and_court_executions : PenaltyGrade.lashes.rank < PenaltyGrade.karet.rank ∧ PenaltyGrade.deathByHeaven.rank < PenaltyGrade.karet.rank ∧ PenaltyGrade.karet.rank < PenaltyGrade.chenek.rank ∧ PenaltyGrade.karet.rank < PenaltyGrade.sekilah.rank := by decide +kernel

/-- [Keritot 2a:2] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): והבא אל המקדש טמא -/
theorem entering_temple_impure_requires_temple : mitzvahObligates (MitzvahSpec.mk .negative .templeAndSacrifice false false false true false .karet) (ObligationSubject.mk true false true true true) = true ∧ mitzvahObligates (MitzvahSpec.mk .negative .templeAndSacrifice false false false true false .karet) (ObligationSubject.mk true false true true false) = false := by decide +kernel

end Daf_2a

namespace Daf_4a
open Talmud.Semantics.Deontic

/-- [Keritot 4a:29] (beraita, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): שתי שמות בהעלם אחת – חייב שתים -/
theorem keritot_4a_bat_achat_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Keritot 4a:32] (beraita, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אכל חלב נבלה, אכל חלב מוקדשין – חייב שתים -/
theorem keritot_4a_mosif_layering_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Keritot 4a:33] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): ורבי ישמעאל היא, דאמר: לוקה שלש -/
theorem keritot_4a_kolel_layering_split : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_4a

namespace Daf_4b
open Talmud.Semantics.Deontic

/-- [Keritot 4b:3] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אכל חלב נבילה -/
theorem chelev_nevelah_kolel_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Keritot 4b:4] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הא תלתא לאוין -/
theorem third_lav_zarut_mosif_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Keritot 4b:11] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אין בו אלא אזהרה אחת -/
theorem dam_single_warning_plain_vs_simultaneous : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_4b

namespace Daf_14a
open Talmud.Semantics.Deontic

/-- [Keritot 14a:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): נהי דאיסור חל על איסור לית ליה, איסור כולל ואיסור מוסיף אית ליה -/
theorem keritot_14a_meir_plain_denied_kolel_mosif_allowed : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = true := by decide +kernel

/-- [Keritot 14a:2] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מיגו דאסיר בחתיכות טהורות – איתוסף ביה נמי איסורא עילוי חלב -/
theorem keritot_14a_tahor_becomes_tamei_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Keritot 14a:3] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מיגו דאיתוסף ביה איסורא דהנאה – איתוסף ביה לגבי חלב -/
theorem keritot_14a_hekdesh_benefit_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

end Daf_14a

namespace Daf_14b
open Talmud.Semantics.Deontic

/-- [Keritot 14b:1] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): איסור מוסיף ואיסור כולל אית ליה -/
theorem keritot_14b_meir_mosif_kolel_not_plain : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true := by decide +kernel

/-- [Keritot 14b:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דאיסור בתו ואחותו בהדי הדדי אתי -/
theorem keritot_14b_bat_achat_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Keritot 14b:9] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ומי אית ליה לרבי יוסי איסור חל על איסור -/
theorem keritot_14b_yosi_plain_and_kolel_rejected : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.kolel = false := by decide +kernel

/-- [Keritot 14b:12] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מודה רבי יוסי באיסור מוסיף -/
theorem keritot_14b_yosi_admits_mosif : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahCapital LayerMechanism.mosif = false := by decide +kernel

end Daf_14b

namespace Daf_21b
open Talmud.Semantics.Kashrut

/-- [Keritot 21b:7] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אלא מאי כולו היתר – דלא בעי שחיטה -/
theorem keritot_21b_fish_no_shechita_needed : evaluateFoodKosher (⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ : FoodItem) = DietaryStatus.kosherPareve := by decide +kernel

/-- [Keritot 21b:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): יצא דם דגים ודם חגבים שכולו היתר -/
theorem keritot_21b_locust_pareve_without_shechita : evaluateFoodKosher (⟨.kosherLocust, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ : FoodItem) = DietaryStatus.kosherPareve := by decide +kernel

/-- [Keritot 21b:7] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): דלא בעי שחיטה -/
theorem keritot_21b_mammal_bird_need_shechita_unlike_fish : evaluateFoodKosher (⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ : FoodItem) = DietaryStatus.kosherPareve ∧ evaluateFoodKosher (⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ : FoodItem) = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher (⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, true⟩ : FoodItem) = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_21b

namespace Daf_23a
open Talmud.Semantics.Deontic

/-- [Keritot 23a:14] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ומי אמר רבי שמעון איסור חל איסור -/
theorem rshimon_no_kolel_mosif_layering : prohibitionTakesEffect .rShimon .torahSimple .torahKaret .kolel = false ∧ prohibitionTakesEffect .rShimon .torahSimple .torahKaret .mosif = false := by decide +kernel

/-- [Keritot 23a:17] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ולא קאתי איסור יום כיפורים דחמור וחייל על נבלה דקל הוא -/
theorem heavier_second_prohibition_still_blocked_rshimon : Severity.rank .torahSimple < Severity.rank .torahKaret ∧ prohibitionTakesEffect .rShimon .torahSimple .torahKaret .plain = false := by decide +kernel

/-- [Keritot 23a:18] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): בקדשים גלי רחמנא דאתי איסור חל על איסור -/
theorem kodashim_layering_exception : prohibitionTakesEffect .rShimon .torahSimple .torahKaret .batAchat = true ∧ prohibitionTakesEffect .chachamim .torahSimple .torahKaret .mosif = true := by decide +kernel

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.Deontic

/-- [Keritot 23b:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דהא רבי סבירא ליה איסור חל על איסור -/
theorem rabbi_issur_chal_al_issur_kolel : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahCapital LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahCapital LayerMechanism.kolel = false := by decide +kernel

/-- [Keritot 23b:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואתי איסור מיתה חייל על איסור כרת -/
theorem meilah_death_atop_karet_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahCapital LayerMechanism.mosif = true := by decide +kernel

/-- [Keritot 23b:8] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): בקדשים נמי אין איסור חל על איסור -/
theorem kodashim_layering_dispute : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahCapital LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahCapital LayerMechanism.mosif = true := by decide +kernel

/-- [Keritot 23b:10] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דתרוייהו בהדדי אתו -/
theorem vladei_kodashim_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahCapital LayerMechanism.batAchat = true := by decide +kernel

end Daf_23b

end Talmud.Semantics.Corpus.Keritot
