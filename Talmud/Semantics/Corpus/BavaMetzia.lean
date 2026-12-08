import Talmud.Semantics.Deontic
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bava Metzia.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 5 | Verified theorems: 12 -/

namespace Talmud.Semantics.Corpus.BavaMetzia

namespace Daf_30a
open Talmud.Semantics.Deontic

/-- [Bava Metzia 30a:16] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ולא אתי עשה ודחי את לא תעשה ועשה -/
theorem bm30a_aseh_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Bava Metzia 30a:16] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): האי עשה והאי לא תעשה ועשה -/
theorem bm30a_simple_lav_overridden_but_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_30a

namespace Daf_32a
open Talmud.Semantics.Deontic

/-- [Bava Metzia 32a:15] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): ולא אתי עשה ודחי את לא תעשה ועשה -/
theorem bm32a_aseh_not_override_lav_ve_aseh : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Bava Metzia 32a:16] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): קא משמע לן דלא לשמע ליה -/
theorem bm32a_simple_lav_overridden_double_not : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahSimple } = true ∧ asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

end Daf_32a

namespace Daf_41b
open Talmud.Semantics.MetaRules

/-- [Bava Metzia 41b:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): שלא תאמר, דיו לבא מן הדין להיות כנידון -/
theorem bm41b_dayo_caps_kal_vachomer : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full = PenaltyTier.half := by decide +kernel

/-- [Bava Metzia 41b:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): מה שואל בבעלים פטור -/
theorem bm41b_exempt_source_caps_all : ∀ (s : DayoShitta) (u : PenaltyTier), kerenInVictimDomain s PenaltyTier.exempt u = PenaltyTier.exempt := by intro s u; cases s <;> cases u <;> decide

/-- [Bava Metzia 41b:7] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): שלא תאמר דיו לבא מן הדין להיות כנדון -/
theorem bm41b_dayo_shitot_differ : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_41b

namespace Daf_94a
open Talmud.Semantics.Status

/-- [Bava Metzia 94a:7] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): מעשה קודם לתנאי – אינו תנאי -/
theorem bm94a_act_before_condition_void : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Bava Metzia 94a:14] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא אי אפשר לו לקיימו – תנאו בטל -/
theorem bm94a_impossible_condition_void : tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := false, notAgainstTorah := true } : TenaiForm) = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := false, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Bava Metzia 94a:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): אבא חלפתא איש כפר חנניא אמר משום רבי מאיר -/
theorem bm94a_meir_requires_condition_before_act : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_94a

namespace Daf_95a
open Talmud.Semantics.MetaRules

/-- [Bava Metzia 95a:15] (memra, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): דיו לבא מן הדין להיות כנדון -/
theorem bm95a_dayo_caps_at_source : kerenInVictimDomain DayoShitta.chachamim PenaltyTier.exempt PenaltyTier.full = PenaltyTier.exempt := by decide +kernel

/-- [Bava Metzia 95a:16] (machloket, kernel=MetaRules, app_votes=2/3, stmt_votes=1/3): אלא למאן דלית ליה דיו מאי איכא למימר -/
theorem bm95a_dayo_shittot_differ : kerenInVictimDomain DayoShitta.rTarfon PenaltyTier.half PenaltyTier.full ≠ kerenInVictimDomain DayoShitta.chachamim PenaltyTier.half PenaltyTier.full := by decide +kernel

end Daf_95a

end Talmud.Semantics.Corpus.BavaMetzia
