import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Pesachim.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 14 | Verified theorems: 40 -/

namespace Talmud.Semantics.Corpus.Pesachim

namespace Daf_9a
open Talmud.Semantics.MetaRules

/-- [Pesachim 9a:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אימור הוה, אימור לא הוה -/
theorem pesachim_9a_double_doubt_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true := by decide +kernel

/-- [Pesachim 9a:6] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הוי ספק וודאי, ואין ספק מוציא מידי ודאי -/
theorem pesachim_9a_single_doubt_not_enough : sfekSfeikaPermits ⟨true, false, true⟩ = false ∧ sfekSfeikaPermits ⟨false, true, true⟩ = false := by decide +kernel

/-- [Pesachim 9a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספק וספק הוא -/
theorem pesachim_9a_safek_vesafek_characterization : ∀ a b c : Bool, sfekSfeikaPermits ⟨a, b, c⟩ = true ↔ (a = true ∧ b = true ∧ c = true) := by decide +kernel

end Daf_9a

namespace Daf_9b
open Talmud.Semantics.MetaRules

/-- [Pesachim 9b:2] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): והוי ספק וספק -/
theorem pesachim_9b_sfek_sfeika_requires_independence : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

/-- [Pesachim 9b:11] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ספיקו אסור -/
theorem pesachim_9b_kavua_stringent_despite_majority : permittedByEvidence EvidenceRule.standardRov ⟨true, true, true⟩ = false := by decide +kernel

/-- [Pesachim 9b:12] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הלך אחר הרוב -/
theorem pesachim_9b_nimtza_follows_rov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

end Daf_9b

namespace Daf_18b
open Talmud.Semantics.MetaRules

/-- [Pesachim 18b:2] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין להיות כנדון -/
theorem chachamim_dayo_caps_at_half : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Pesachim 18b:2] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem rtarfon_drops_dayo_when_vacuous : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Pesachim 18b:2] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem dayo_shitot_differ_on_vacuous_case : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_18b

namespace Daf_25a
open Talmud.Semantics.Deontic

/-- [Pesachim 25a:2] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=2/3): שכן ענוש כרת -/
theorem chametz_karet_outranks_basar_bechalav_lav : Severity.rank Severity.torahKaret > Severity.rank Severity.torahSimple ∧ Severity.rank Severity.torahSimple > Severity.rank Severity.rabbinic := by decide +kernel

/-- [Pesachim 25a:9] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): זרוע ובא, הוסיף — אין, לא הוסיף — לא -/
theorem kilayim_added_only_if_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Pesachim 25a:7] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כלאי הכרם עיקרן נאסרין -/
theorem kilayim_initial_prohibition_from_permitted : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_25a

namespace Daf_31a
open Talmud.Semantics.Status

/-- [Pesachim 31a:2] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): אביי אמר, למפרע הוא גובה -/
theorem abaye_retroactive_no_violation : violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Pesachim 31a:2] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): ורבא אמר, מכאן ולהבא הוא גובה -/
theorem rava_prospective_violation_before_cancel : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Pesachim 31a:10] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): דמר סבר למפרע הוא גובה, ומר סבר מכאן ולהבא הוא גובה -/
theorem retroactive_vs_prospective_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_31a

namespace Daf_35b
open Talmud.Semantics.Deontic

/-- [Pesachim 35b:20] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאמר: אין איסור חל על איסור -/
theorem rShimon_no_kolel_no_mosif_but_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Pesachim 35b:20] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הא מני, רבי שמעון היא -/
theorem rShimon_vs_chachamim_layering : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

/-- [Pesachim 35b:20] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואיסורא דחמץ להיכן אזלא? -/
theorem chametz_does_not_attach_to_tevel_rShimon : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahKaret LayerMechanism.plain = true := by decide +kernel

end Daf_35b

namespace Daf_43a
open Talmud.Semantics.Deontic

/-- [Pesachim 43a:13] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): על עירובו — בלאו, דברי רבי אליעזר -/
theorem eliezer_mixture_lav_below_karet : Severity.rank Severity.permitted < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Pesachim 43a:13] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): על עירובו — בלא כלום -/
theorem sages_mixture_nothing_below_lav : Severity.rank Severity.permitted = 0 ∧ Severity.rank Severity.permitted < Severity.rank Severity.torahSimple ∧ Severity.rank Severity.permitted < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Pesachim 43a:18] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יכול יהא ענוש כרת? תלמוד לומר -/
theorem mixture_lav_not_karet_but_prohibited : Severity.torahSimple ≠ Severity.torahKaret ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_43a

namespace Daf_47b
open Talmud.Semantics.Deontic

/-- [Pesachim 47b:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לוקה חמש -/
theorem pesachim_47b_layered_lashes_kolel_mosif : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .kolel = true ∧ prohibitionTakesEffect .rShimon .torahSimple .torahSimple .kolel = false ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .mosif = true := by decide +kernel

/-- [Pesachim 47b:7] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אפיק הבערה, ועייל גיד הנשה של נבילה -/
theorem pesachim_47b_neveilah_gid_simultaneous : prohibitionTakesEffect .rShimon .torahSimple .torahSimple .batAchat = true ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .batAchat = true ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .batAchat = true := by decide +kernel

/-- [Pesachim 47b:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): והיה ביום הששי והכינו -/
theorem pesachim_47b_mukzeh_on_permitted_object : prohibitionTakesEffect .rShimon .permitted .torahSimple .plain = true ∧ prohibitionTakesEffect .chachamim .permitted .torahSimple .plain = true := by decide +kernel

end Daf_47b

namespace Daf_65b
open Talmud.Semantics.Deontic

/-- [Pesachim 65b:10] (mishnah, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אבל צלייתו והדחת קרביו — אינן דוחין את השבת -/
theorem pesachim_65b_roasting_not_override : asehOverridesLav {simultaneous := false, canFulfillBoth := true, lavSeverity := Severity.rabbinic} = false ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic} = true := by decide +kernel

/-- [Pesachim 65b:11] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): אלו, שהן משום שבות — לא ידחו את השבת -/
theorem pesachim_65b_eliezer_kal_vachomer_shevut : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple} = true ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic} = true := by decide +kernel

/-- [Pesachim 65b:12] (terutz, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): הזאה תוכיח, שהיא משום מצוה, והיא משום שבות, ואינה דוחה את השבת -/
theorem pesachim_65b_akiva_hazaah_counterexample : asehOverridesLav {simultaneous := false, canFulfillBoth := true, lavSeverity := Severity.rabbinic} = false ∧ asehOverridesLav {simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple} = true := by decide +kernel

end Daf_65b

namespace Daf_83b
open Talmud.Semantics.Deontic

/-- [Pesachim 83b:11] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ניתי עשה וידחי לא תעשה -/
theorem pesachim_83b_kushya_aseh_overrides_simple_lav : asehOverridesLav ({ simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = true := by decide +kernel

/-- [Pesachim 83b:12] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ליתן לו בקר שני לשריפתו -/
theorem pesachim_83b_terutz_second_morning_no_override : asehOverridesLav ({ simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } : OverrideCase) = false := by decide +kernel

/-- [Pesachim 83b:14] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ולא מכשיריו -/
theorem pesachim_83b_rava_preparations_not_simultaneous : asehOverridesLav ({ simultaneous := false, canFulfillBoth := false, lavSeverity := Severity.torahSimple } : OverrideCase) = false := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.Deontic

/-- [Pesachim 84a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואין עשה דוחה לא תעשה ועשה -/
theorem pesachim_84a_aseh_not_override_double : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Pesachim 84a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דיום טוב — עשה הוא -/
theorem pesachim_84a_simple_lav_overridden_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_84a

namespace Daf_85a
open Talmud.Semantics.Deontic

/-- [Pesachim 85a:3] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ואל תתמה, שהרי יבא עשה וידחה לא תעשה -/
theorem pesachim_85a_aseh_docheh_lav_marrow : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Pesachim 85a:6] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): נקלוף ביה פורתא ונתבריה -/
theorem pesachim_85a_no_override_when_both_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false := by decide +kernel

end Daf_85a

namespace Daf_87a
open Talmud.Semantics.Status

/-- [Pesachim 87a:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה יש ברירה -/
theorem pesachim_87a_yesh_bereirah_works_everywhere : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 87a:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בשעת שחיטה -/
theorem pesachim_87a_no_bereirah_needed_strict_reading : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.rabbinic = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.neverBereirah Talmud.Semantics.Status.LawLevel.torah = false := by decide +kernel

/-- [Pesachim 87a:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): שמעת מינה יש ברירה -/
theorem pesachim_87a_bereirah_shittot_differ_on_torah : Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.einBereirah Talmud.Semantics.Status.LawLevel.torah = false ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.einBereirah Talmud.Semantics.Status.LawLevel.rabbinic = true ∧ Talmud.Semantics.Status.bereirahValid Talmud.Semantics.Status.BereirahShitta.yeshBereirah Talmud.Semantics.Status.LawLevel.torah = true := by decide +kernel

end Daf_87a

namespace Daf_89a
open Talmud.Semantics.Status

/-- [Pesachim 89a:16] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): שמע מינה יש ברירה -/
theorem pesachim_89a_yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 89a:17] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): כדי לזרזן במצות קאמר -/
theorem pesachim_89a_ein_bereirah_blocks_torah_only : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Pesachim 89a:18] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אי אמרת דלא אמנינהו מעיקרא -/
theorem pesachim_89a_torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s h; cases s <;> first | rfl | (revert h; decide +kernel)

end Daf_89a

end Talmud.Semantics.Corpus.Pesachim
