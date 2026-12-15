import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Tamid.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 1 | Verified theorems: 3 -/

namespace Talmud.Semantics.Corpus.Tamid

namespace Daf_31b
open Talmud.Semantics.TempleAndPurity

/-- [Tamid 31b:14] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=2/3): תמיד של שחר – היה נשחט על קרן צפונית מערבית -/
theorem tamid_morning_north_valid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Tamid 31b:14] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ושל בין הערבים – היה נשחט על קרן צפונית מזרחית -/
theorem tamid_evening_north_only_distinction : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid := by decide +kernel

/-- [Tamid 31b:14] (beraita, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): היה נשחט על קרן צפונית מערבית, על טבעת שניה -/
theorem tamid_valid_only_in_north : ∀ loc : SlaughterLocation, evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := loc, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid → loc = SlaughterLocation.northOfAltar := by intro loc; cases loc <;> decide +kernel

end Daf_31b

end Talmud.Semantics.Corpus.Tamid
