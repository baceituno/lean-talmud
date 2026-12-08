import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Zevachim.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 11 | Verified theorems: 33 -/

namespace Talmud.Semantics.Corpus.Zevachim

namespace Daf_3a
open Talmud.Semantics.Status

/-- [Zevachim 3a:6] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): דילמא שאני התם, דאין ברירה -/
theorem ein_bereirah_fails_torah_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Zevachim 3a:5] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולאיזה שארצה אגרש -/
theorem torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true → s = BereirahShitta.yeshBereirah := by intro s; cases s <;> decide

/-- [Zevachim 3a:5] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ולאיזה שארצה אגרש -/
theorem ein_bereirah_true_implies_rabbinic : ∀ l : LawLevel, bereirahValid BereirahShitta.einBereirah l = true → l = LawLevel.rabbinic := by intro l; cases l <;> decide

end Daf_3a

namespace Daf_32b
open Talmud.Semantics.Deontic

/-- [Zevachim 32b:5] (mishnah, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מוטב יבוא עשה שיש בו כרת, וידחה עשה שאין בו כרת -/
theorem karet_aseh_overrides_simple_and_blocked_if_fulfillable : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := true, lavSeverity := Severity.torahSimple } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 32b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): טבול יום אל יכנס למחנה לויה -/
theorem yochanan_rabbinic_restriction_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 32b:7] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אידי ואידי עשה שיש בו כרת הוא -/
theorem karet_level_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahKaret } = false ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.rabbinic } = true := by decide +kernel

end Daf_32b

namespace Daf_43b
open Talmud.Semantics.MetaRules

/-- [Zevachim 43b:14] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין -/
theorem dayo_caps_chachamim : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 43b:14] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין -/
theorem dayo_tarfon_vs_chachamim : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full ∧ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 43b:14] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיו לבא מן הדין -/
theorem dayo_chachamim_strict_always : ∀ b u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim b u = b := by intro b u; rfl

end Daf_43b

namespace Daf_69b
open Talmud.Semantics.MetaRules

/-- [Zevachim 69b:4] (mishnah, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): דיה כנבלת בהמה -/
theorem yosi_dayo_caps_at_half : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Zevachim 69b:2] (mishnah, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): אמר רבי מאיר: קל וחומר -/
theorem meir_kal_vachomer_uncapped : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full = PenaltyTier.full := by decide +kernel

/-- [Zevachim 69b:5] (kushya, kernel=MetaRules, app_votes=2/3, stmt_votes=2/3): ורבי מאיר לא דריש -/
theorem meir_yosi_dayo_machloket : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

/-- [Zevachim 69b:6] (beraita, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): אלא דיו לבא מן הדין להיות כנדון -/
theorem dayo_strict_ignores_uncapped : ∀ u : PenaltyTier, kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half u = PenaltyTier.half := by intro u; rfl

end Daf_69b

namespace Daf_70a
open Talmud.Semantics.Deontic

/-- [Zevachim 70a:8] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא איסור נבילה ויחול על איסור חלב -/
theorem zev70a_neveilah_chal_al_chelev : prohibitionTakesEffect .chachamim .torahKaret .torahSimple .mosif = true ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .kolel = true := by decide +kernel

/-- [Zevachim 70a:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואי אשמעינן טריפה -/
theorem zev70a_plain_fails_but_batachat_holds : prohibitionTakesEffect .chachamim .torahKaret .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .batAchat = true := by decide +kernel

/-- [Zevachim 70a:8] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא איסור טריפה ויחול על איסור חלב -/
theorem zev70a_shitta_contrast_layering : prohibitionTakesEffect .rShimon .torahKaret .torahSimple .mosif = false ∧ prohibitionTakesEffect .chachamim .torahKaret .torahSimple .mosif = true := by decide +kernel

end Daf_70a

namespace Daf_73a
open Talmud.Semantics.MetaRules

/-- [Zevachim 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): כל דפריש – מרובא פריש -/
theorem zev73a_rov_when_not_fixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Zevachim 73a:9] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כל דפריש – מרובא פריש -/
theorem zev73a_nonfixed_follows_majority : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Zevachim 73a:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הוה ליה קבוע -/
theorem zev73a_kavua_blocks_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

end Daf_73a

namespace Daf_73b
open Talmud.Semantics.MetaRules

/-- [Zevachim 73b:1] (mishnah, kernel=MetaRules, app_votes=3/3, stmt_votes=3/3): וכל קבוע כמחצה על מחצה דמי -/
theorem kavua_never_permitted_by_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Zevachim 73b:1] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): מרובא פריש -/
theorem rov_permits_when_not_kavua : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Zevachim 73b:1] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): כמחצה על מחצה דמי -/
theorem kavua_blocks_rov_distinction : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } ≠ permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := true } := by decide +kernel

end Daf_73b

namespace Daf_74a
open Talmud.Semantics.MetaRules

/-- [Zevachim 74a:8] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ששים למקום אחד – אוסרות -/
theorem zevachim_74a_fixed_place_never_permitted : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

/-- [Zevachim 74a:8] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): איסורא ברובא איתיה -/
theorem zevachim_74a_rov_not_karov : permittedByEvidence EvidenceRule.standardRov ⟨false, true, false⟩ = true ∧ permittedByEvidence EvidenceRule.karovPriority ⟨false, true, false⟩ = false := by decide +kernel

/-- [Zevachim 74a:10] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): ספק עבודה זרה אסורה, וספק ספיקה מותרת -/
theorem zevachim_74a_sfek_sfeika_permits : sfekSfeikaPermits ⟨true, true, true⟩ = true ∧ sfekSfeikaPermits ⟨true, true, false⟩ = false := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.MetaRules

/-- [Zevachim 74b:3] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הותרו כולן -/
theorem reish_lakish_rov_permits : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true := by decide +kernel

/-- [Zevachim 74b:9] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): ושאר אסורין עד שיפתחו -/
theorem fixed_source_stays_forbidden : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } : EvidenceCase) = false := by decide +kernel

/-- [Zevachim 74b:3] (terutz, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): הך דנפל – דאיסורא נפל -/
theorem rov_beats_karov_in_mixture : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

end Daf_74b

namespace Daf_97b
open Talmud.Semantics.Deontic

/-- [Zevachim 97b:4] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): וניתי עשה ולידחי את לא תעשה -/
theorem zev97b_kushya_aseh_overrides_simple_lav : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true := by decide +kernel

/-- [Zevachim 97b:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואין עשה דוחה את לא תעשה ועשה -/
theorem zev97b_ravashi_no_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false ∧ Severity.rank Severity.torahSimple < Severity.rank Severity.torahDouble := by decide +kernel

end Daf_97b

namespace Daf_108a
open Talmud.Semantics.Deontic

/-- [Zevachim 108a:12] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): שכן טומאת הגוף בכרת -/
theorem zev_108a_body_impurity_karet_outranks_flesh : Severity.rank Severity.torahSimple < Severity.rank Severity.torahKaret ∧ Severity.rank Severity.rabbinic < Severity.rank Severity.torahKaret := by decide +kernel

/-- [Zevachim 108a:14] (machloket, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): דרבנן סברי אמרינן מיגו -/
theorem zev_108a_migo_dispute_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Zevachim 108a:15] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): תיתי טומאת הגוף דחמירא, ותחול על טומאת בשר -/
theorem zev_108a_yosi_mosif_objection : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

end Daf_108a

end Talmud.Semantics.Corpus.Zevachim
