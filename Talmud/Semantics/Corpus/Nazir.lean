import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Nazir.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 23 | Verified theorems: 63 -/

namespace Talmud.Semantics.Corpus.Nazir

namespace Daf_4a
open Talmud.Semantics.Deontic

/-- [Nazir 4a:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי שמעון לית ליה איסור חל על איסור -/
theorem nazir_4a_rshimon_no_layering : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Nazir 4a:2] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אתיא נזירות חיילא על שבועה -/
theorem nazir_4a_nazirut_on_oath_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Nazir 4a:7] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): האוכל נבילה ביום הכפורים -/
theorem nazir_4a_rshimon_yom_kippur_neveilah : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

end Daf_4a

namespace Daf_11a
open Talmud.Semantics.Status

/-- [Nazir 11a:4] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הריני נזיר על מנת שאהא שותה יין ומיטמא למתים -/
theorem nazir_al_menat_yayin_vow_stands : conditionalActHolds TenaiShitta.rMeir ⟨false, false, true, true, false⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, true, true, false⟩ false = true := by decide +kernel

/-- [Nazir 11a:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): דהוה ליה מתנה על מה שכתוב בתורה -/
theorem ravina_against_torah_voids_even_perfect_form : tenaiValid TenaiShitta.rMeir ⟨true, true, true, true, false⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- [Nazir 11a:8] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): מפני שהוא מתנה על מה שכתוב בתורה -/
theorem beraita_matneh_al_mah_shekatuv_tenao_batel : ∀ a b c d : Bool, tenaiValid TenaiShitta.rMeir ⟨a, b, c, d, false⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨a, b, c, d, false⟩ = false := by decide +kernel

end Daf_11a

namespace Daf_17a
open Talmud.Semantics.Deontic

/-- [Nazir 17a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מיחל — כולי עלמא לא פליגי דחיילא -/
theorem nazir_vow_takes_effect_on_permitted_base : ∀ (s : LayeringShitta) (m : LayerMechanism), prohibitionTakesEffect s Severity.permitted Severity.torahSimple m = true := by intro s m; cases s <;> cases m <;> rfl

/-- [Nazir 17a:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואי סלקא דעתך לא חיילא, אמאי עולה לו מן המנין -/
theorem no_layering_plain_vs_permitted_base : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_17a

namespace Daf_19a
open Talmud.Semantics.Status

/-- [Nazir 19a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=3/3): אי קסבר בעל מיעקר עקר -/
theorem nazir19a_uproot_never_violates : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nazir 19a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=3/3): אי קסבר בעל מיגז גייז -/
theorem nazir19a_cut_off_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Nazir 19a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=3/3): אי קסבר בעל מיגז גייז, עולת העוף נמי לייתי -/
theorem nazir19a_uproot_vs_cutoff_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_19a

namespace Daf_21b
open Talmud.Semantics.Status

/-- [Nazir 21b:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): בעל מיעקר עקר, או דלמא מיגז גייז -/
theorem nazir_21b_hatarah_uproots_all_times : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nazir 21b:11] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ואי סלקא דעתך בעל מיעקר עקר — אמאי סופגת ארבעים -/
theorem nazir_21b_lashes_distinguish_hafarah_from_hatarah : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

/-- [Nazir 21b:12] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): היפר לה בעלה והיא לא ידעה, והיתה שותה יין ומטמאה למתים — אינה סופגת את הארבעים -/
theorem nazir_21b_no_lashes_after_hafarah : violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

end Daf_21b

namespace Daf_22a
open Talmud.Semantics.Status

/-- [Nazir 22a:2] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ואי סלקא דעתך בעל מיגז גייז -/
theorem hafarah_prospective_cut : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Nazir 22a:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואלא מאי, מיעקר עקר -/
theorem hatarah_differs_from_hafarah : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

/-- [Nazir 22a:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמע מינה: בעל מיגז גייז -/
theorem baal_migaz_gayiz_vs_hatarah : (∀ t : Fin 3, violatesVow CancelMode.hatarah 2 t.val = false) ∧ (∀ t : Fin 2, violatesVow CancelMode.hafarah 2 t.val = true) := by decide +kernel

end Daf_22a

namespace Daf_22b
open Talmud.Semantics.Status

/-- [Nazir 22b:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא הפר לה בעלה -/
theorem nazir22b_hafarah_prospective_only : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nazir 22b:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): כמיקמי דליפר לה בעלה, ואסירא -/
theorem nazir22b_before_annulment_forbidden : violatesVow CancelMode.hafarah 2 0 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.none 2 5 = true := by decide +kernel

/-- [Nazir 22b:8] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): מפני שתלה נדרו בנדרה -/
theorem nazir22b_conditional_vow_follows_condition : conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, false, false, true, true⟩ false = false := by decide +kernel

end Daf_22b

namespace Daf_23a
open Talmud.Semantics.Status

/-- [Nazir 23a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה סופגת את הארבעים -/
theorem nazir_23a_uncancelled_vow_violates : violatesVow CancelMode.none 2 1 = true := by decide +kernel

/-- [Nazir 23a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): אינה סופגת את הארבעים -/
theorem nazir_23a_hafarah_then_act_no_violation : violatesVow CancelMode.hafarah 1 2 = false ∧ violatesVow CancelMode.none 1 2 = true := by decide +kernel

/-- [Nazir 23a:2] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=2/3): והיא לא ידעה שהפר לה בעלה -/
theorem nazir_23a_hafarah_prospective_only : ∀ c a : Nat, c ≤ a → violatesVow CancelMode.hafarah c a = false := by intro c a h; show decide (a < c) = false; exact decide_eq_false (Nat.not_lt.mpr h)

end Daf_23a

namespace Daf_29a
open Talmud.Semantics.Deontic

/-- [Nazir 29a:9] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הקפת כל הראש מדרבנן, וחינוך מדרבנן -/
theorem nazir_chinuch_rabbinic_overrides_rabbinic_haqqafa : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true := by decide +kernel

/-- [Nazir 29a:11] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): חולין בעזרה לאו דאורייתא -/
theorem nazir_rabbinic_status_below_torah : Severity.rabbinic.rank < Severity.torahSimple.rank ∧ Severity.permitted.rank < Severity.rabbinic.rank := by decide +kernel

end Daf_29a

namespace Daf_29b
open Talmud.Semantics.Deontic

/-- [Nazir 29b:2] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): ודילמא מיחייב עליה, משום דמיתחזי כתרין איסורין מדרבנן -/
theorem nazir_29b_two_prohibitions_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nazir 29b:6] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): ואתיא דאורייתא דחיא דרבנן -/
theorem nazir_29b_torah_overrides_rabbinic : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Nazir 29b:7] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): אתי חינוך דרבנן ודחי מופלא הסמוך לאיש דרבנן -/
theorem nazir_29b_chinukh_overrides_rabbinic_only : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

end Daf_29b

namespace Daf_31b
open Talmud.Semantics.Status

/-- [Nazir 31b:10] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): נשאל לחכם והתירו -/
theorem nazir_hatarah_retroactive : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nazir 31b:10] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ונשאל לחכם ואסרו -/
theorem nazir_forbidden_counts_from_vow : violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.none 2 0 = true := by decide +kernel

/-- [Nazir 31b:11] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אתם מודים בזה שהוא הקדש טעות שתצא ותרעה בעדר -/
theorem nazir_permitted_differs_from_forbidden : ∀ c a : Nat, violatesVow CancelMode.hatarah c a ≠ violatesVow CancelMode.none c a := by intro c a; simp [violatesVow]

end Daf_31b

namespace Daf_32a
open Talmud.Semantics.Status

/-- [Nazir 32a:7] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): כיון דאיגלאי מילתא דלאו שפיר נזר -/
theorem nazir_32a_hatarah_retroactive_uproots : ∀ c a : Nat, violatesVow CancelMode.hatarah c a = false := by intro c a; rfl

/-- [Nazir 32a:8] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): איתעקר נמי תמורה -/
theorem nazir_32a_hatarah_vs_hafarah_contrast : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

end Daf_32a

namespace Daf_41a
open Talmud.Semantics.Deontic

/-- [Nazir 41a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואם לאו — יבא עשה וידחה את לא תעשה -/
theorem nazir_41a_aseh_overrides_when_cannot_both : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Nazir 41a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אם אתה יכול לקיים את שניהם — מוטב -/
theorem nazir_41a_no_override_when_both_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Nazir 41a:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כי עביד במלקט וברהיטני -/
theorem nazir_41a_scissors_case_no_override_regardless_of_simultaneity : ∀ sim : Bool, asehOverridesLav { simultaneous := sim, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_41a

namespace Daf_41b
open Talmud.Semantics.Deontic

/-- [Nazir 41b:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאתי עשה ודחי את לא תעשה -/
theorem nazir_41b_aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Nazir 41b:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי אליעזר, דאתי עשה ודחי את לא תעשה מנליה -/
theorem nazir_41b_override_requires_conflict : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false := by decide +kernel

end Daf_41b

namespace Daf_42b
open Talmud.Semantics.Deontic

/-- [Nazir 42b:1] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): להזהירו על הטומאה, להזהירו על הביאה -/
theorem nazir_42b_tumah_biah_mosif_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Nazir 42b:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הא מיטמא וקאים -/
theorem nazir_42b_already_impure_plain_no_layer : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Nazir 42b:4] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): היה מיטמא למתים כל היום — אינו חייב אלא אחת -/
theorem nazir_42b_mishnah_plain_tumah_single_liability : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_42b

namespace Daf_43a
open Talmud.Semantics.Deontic

/-- [Nazir 43a:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דטומאה וביאה בהדי הדדי קאתיין -/
theorem nazir43a_simultaneous_takes_effect_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Nazir 43a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): משום טומאה — איכא, משום ביאה — ליכא -/
theorem nazir43a_hand_first_plain_no_second_layer : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Nazir 43a:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הא אי אפשר דלא עייל חוטמו ברישא -/
theorem nazir43a_nose_first_sequential_blocks_bi_ah : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

end Daf_43a

namespace Daf_48b
open Talmud.Semantics.Deontic

/-- [Nazir 48b:14] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אבל מילה ופסח, דכרת — לא יטמא למת מצוה -/
theorem met_mitzvah_lav_vs_karet : asehOverridesLav ⟨true, false, Severity.torahSimple⟩ = true ∧ asehOverridesLav ⟨true, false, Severity.torahKaret⟩ = false := by decide +kernel

/-- [Nazir 48b:13] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): מה לי חד לאו, מה לי תרין לאוין -/
theorem one_lav_or_two_lavs_same_override : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ asehOverridesLav ⟨true, false, Severity.torahSimple⟩ = true := by decide +kernel

end Daf_48b

namespace Daf_54b
open Talmud.Semantics.TempleAndPurity

/-- [Nazir 54b:6] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וכלים הנוגעים במת -/
theorem vessel_touching_corpse_becomes_av : transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel = TumahLevel.av := by decide +kernel

/-- [Nazir 54b:6] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): וכלים הנוגעים במת -/
theorem terumah_touching_corpse_vessel_becomes_rishon : transmitTumah (transmitTumah TumahLevel.aviAvot PurityTarget.personOrVessel) PurityTarget.terumahFood = TumahLevel.rishon := by decide +kernel

end Daf_54b

namespace Daf_58a
open Talmud.Semantics.Deontic

/-- [Nazir 58a:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): יבוא עשה וידחה את לא תעשה -/
theorem nazir_58a_aseh_overrides_when_conflict : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Nazir 58a:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אם אתה יכול לקיים את שניהם — מוטב -/
theorem nazir_58a_no_override_if_both_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

/-- [Nazir 58a:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): למידחי את לא תעשה ועשה -/
theorem nazir_58a_double_lav_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_58a

namespace Daf_58b
open Talmud.Semantics.Deontic

/-- [Nazir 58b:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דלא אתי עשה ודחי את לא תעשה ועשה -/
theorem nazir_58b_aseh_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahDouble := by decide +kernel

/-- [Nazir 58b:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): משמע למידחי לאו גרידא -/
theorem nazir_58b_simple_lav_overridden_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Nazir 58b:12] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): העברת שיער אינה מדברי תורה, אלא מדברי סופרים -/
theorem nazir_58b_hair_removal_rabbinic_tier : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true := by decide +kernel

end Daf_58b

namespace Daf_59a
open Talmud.Semantics.Mitzvot

/-- [Nazir 59a:1] (memra, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): המעביר בית השחי ובית הערוה לוקה משום -/
theorem nazir59a_lo_yilbash_lashes_adult_man : mitzvahObligates (MitzvahSpec.mk .negative .familyAndPersonal false false false false false .lashes) (ObligationSubject.mk true false false false false) = true ∧ (MitzvahSpec.mk .negative .familyAndPersonal false false false false false .lashes).penalty.rank = 1 := by decide +kernel

/-- [Nazir 59a:3] (beraita, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): ואשה שמלת איש ותשב בין האנשים -/
theorem nazir59a_lo_yilbash_binds_adult_woman : mitzvahObligates (MitzvahSpec.mk .negative .familyAndPersonal false false false false false .lashes) (ObligationSubject.mk true true false false false) = true := by decide +kernel

/-- [Nazir 59a:1] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): הרי זה עובר משום -/
theorem nazir59a_lashes_stricter_than_mere_prohibition : (MitzvahSpec.mk .negative .familyAndPersonal false false false false false .lashes).penalty.rank > (MitzvahSpec.mk .negative .familyAndPersonal false false false false false .none).penalty.rank := by decide +kernel

end Daf_59a

namespace Daf_61a
open Talmud.Semantics.Mitzvot

/-- [Nazir 61a:6] (mishnah, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): נשים ועבדים יש להן נזירות -/
theorem nazir_adult_man_and_woman_obligated : mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.purity, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.lashes } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.negative, domain := MitzvahDomain.purity, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.lashes } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

/-- [Nazir 61a:7] (kushya, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): כל מצוה שהאשה חייבת בה — עבד חייב בה -/
theorem woman_obligated_implies_male_obligated_positive : ∀ tb inc land temple koh isK l t : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.purity, timeBound := tb, womenExplicitlyIncluded := inc, requiresLandOfIsrael := land, requiresTemple := temple, kohanimOnly := koh, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := isK, inLandOfIsrael := l, templeStanding := t } = true → mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.purity, timeBound := tb, womenExplicitlyIncluded := inc, requiresLandOfIsrael := land, requiresTemple := temple, kohanimOnly := koh, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := isK, inLandOfIsrael := l, templeStanding := t } = true := by decide +kernel

/-- [Nazir 61a:7] (terutz, kernel=Mitzvot, app_votes=2/3, stmt_votes=1/3): כל מצוה שהאשה חייבת בה — עבד חייב בה -/
theorem converse_fails_time_bound_positive : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.shabbatAndMoed, timeBound := true, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := true, isKohen := false, inLandOfIsrael := true, templeStanding := true } = false := by decide +kernel

end Daf_61a

namespace Daf_62b
open Talmud.Semantics.Status

/-- [Nazir 62b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הפר לאשתו — הפר עולמית -/
theorem nazir_62b_hafarah_wife_permanent : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.hafarah 2 10 = false := by decide +kernel

/-- [Nazir 62b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): שהוא מפר נדרי אשתו -/
theorem nazir_62b_hafarah_prospective_vs_hatarah : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Nazir 62b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): ואינו מפר נדרי עבדו -/
theorem nazir_62b_no_annulment_slave_still_bound : violatesVow CancelMode.none 2 3 = true ∧ violatesVow CancelMode.none 2 1 = true := by decide +kernel

end Daf_62b

end Talmud.Semantics.Corpus.Nazir
