import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Kashrut
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Chullin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 75 | Verified theorems: 223 -/

namespace Talmud.Semantics.Corpus.Chullin

namespace Daf_3b
open Talmud.Semantics.Kashrut

/-- [Chullin 3b:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): נמצאת סכינו יפה – מותר לאכול משחיטתו -/
theorem valid_shechita_mammal_permitted : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 3b:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ואם לאו – אסור לאכול משחיטתו -/
theorem invalid_shechita_mammal_forbidden : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 3b:5] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ואם לאו – אסור לאכול משחיטתו -/
theorem invalid_shechita_bird_forbidden : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.Kashrut

/-- [Chullin 4a:1] (mishnah, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): מותר לאכול משחיטתו -/
theorem chullin_4a_valid_shechita_bird_permitted : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 4a:1] (mishnah, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): אסור לאכול משחיטתו -/
theorem chullin_4a_invalid_shechita_bird_forbidden : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_4a

namespace Daf_5b
open Talmud.Semantics.Authority

/-- [Chullin 5b:8] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): רבן גמליאל ובית דינו נמנו על שחיטת כותי ואסרוה -/
theorem cuthi_decree_unspread_repealable : actionLawful RepealReading.strictEntrenchment ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

/-- [Chullin 5b:9] (kushya, kernel=Authority, app_votes=2/3, stmt_votes=1/3): קבלה מיניה או לא קבלה מיניה -/
theorem cuthi_decree_if_accepted_entrenched : actionLawful RepealReading.rambam ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

/-- [Chullin 5b:10] (terutz, kernel=Authority, app_votes=2/3, stmt_votes=1/3): מסתברא דשמיע להו ולא קבלוה -/
theorem cuthi_decree_heard_not_accepted_all_readings : actionLawful RepealReading.rambam ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.raavadTosafot ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

end Daf_5b

namespace Daf_9a
open Talmud.Semantics.Kashrut

/-- [Chullin 9a:10] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): בהמה בחייה בחזקת איסור עומדת עד שיודע לך במה נשחטה -/
theorem chullin_9a_no_shechita_forbidden : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = .notKosherTorah := by decide +kernel

/-- [Chullin 9a:10] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): בחזקת היתר עומדת עד שיודע לך במה נטרפה -/
theorem chullin_9a_after_shechita_permitted : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 9a:7] (machloket, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): טרפה, ואסורה באכילה -/
theorem chullin_9a_treifah_forbidden : ∀ s : Bool, evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, s, true, true⟩ = .notKosherTorah := by decide +kernel

end Daf_9a

namespace Daf_11a
open Talmud.Semantics.MetaRules

/-- [Chullin 11a:2] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): זיל בתר רובא -/
theorem chullin_11a_rov_permits_nonfixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Chullin 11a:6] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אלא לאו משום דאמרינן זיל בתר רובא -/
theorem chullin_11a_rov_beats_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Chullin 11a:3] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): רובא דאיתא קמן -/
theorem chullin_11a_rov_follows_majority_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; unfold permittedByEvidence; simp [h]

end Daf_11a

namespace Daf_11b
open Talmud.Semantics.MetaRules

/-- [Chullin 11b:3] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): אלא לאו משום דאמרינן: זיל בתר רובא, ורוב בעילות אחר הבעל. -/
theorem chullin_11b_rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

/-- [Chullin 11b:9] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): וליחוש שמא במקום נקב קא שחיט? -/
theorem chullin_11b_shechita_follows_majority_over_nearest : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Chullin 11b:7] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): אלא לאו משום דאמרינן: זיל בתר רובא. -/
theorem chullin_11b_rov_independent_of_karov : ∀ b : Bool, permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := b } = true := by decide +kernel

end Daf_11b

namespace Daf_12a
open Talmud.Semantics.MetaRules

/-- [Chullin 12a:6] (memra, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב מצויין אצל שחיטה מומחין הן -/
theorem chullin_12a_rov_permits_nonfixed : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Chullin 12a:4] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב מצויין אצל שחיטה מומחין הן -/
theorem chullin_12a_rov_beats_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Chullin 12a:13] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): באשפה שבשוק – דכולי עלמא לא פליגי דאסור -/
theorem chullin_12a_fixed_place_stringent : ∀ r : EvidenceRule, permittedByEvidence r { isFixedPlace := true, majorityPermitted := true, nearestPermitted := true } = false := by intro r; cases r <;> decide

end Daf_12a

namespace Daf_13a
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 13a:3] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): כגון דהוה קיימא עולה בדרום, ואתייה בצפון ושחטה -/
theorem chullin_13a_olah_north_valid_south_invalid : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.valid ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Chullin 13a:12] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): שחיטת נכרי נבלה, ומטמאה במשא -/
theorem chullin_13a_nevelah_carrying_transmission : transmitTumah TumahLevel.av PurityTarget.personOrVessel = TumahLevel.rishon ∧ transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.personOrVessel = TumahLevel.tahor := by decide +kernel

end Daf_13a

namespace Daf_14a
open Talmud.Semantics.Status

/-- [Chullin 14a:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): נשחטה – הובררה דלאכילה עומדת -/
theorem chullin_14a_yesh_bereirah_resolves : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Chullin 14a:6] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): והא לית ליה לרבי יהודה ברירה -/
theorem chullin_14a_no_bereirah_objection : bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

/-- [Chullin 14a:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ומיחל ושותה מיד, דברי רבי מאיר -/
theorem chullin_14a_meir_vs_yehudah_bereirah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

end Daf_14a

namespace Daf_14b
open Talmud.Semantics.Status

/-- [Chullin 14b:1] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): אמר להן: ״לכשיבקע״ -/
theorem rMeir_yesh_bereirah_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Chullin 14b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): מאי שנא לכאן ולכאן דלא, דאין ברירה -/
theorem never_bereirah_fails_even_east_west : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Chullin 14b:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין אדם מתנה על שני דברים כאחד -/
theorem yesh_vs_ein_bereirah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_14b

namespace Daf_27b
open Talmud.Semantics.Kashrut

/-- [Chullin 27b:3] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): אף עוף בשחיטה -/
theorem bird_requires_shechita : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, true⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 27b:3] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): מה בהמה בשחיטה -/
theorem mammal_requires_shechita : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 27b:10] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): דגים שנבראו מן המים – הכשירן בולא כלום -/
theorem fish_kosher_without_shechita : ∀ b : Bool, evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, b, false, false⟩ = .kosherPareve := by decide +kernel

end Daf_27b

namespace Daf_32b
open Talmud.Semantics.Kashrut

/-- [Chullin 32b:12] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): שחט את הקנה ואחר כך ניקבה הריאה -/
theorem reish_lakish_perforation_after_shechita_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 32b:3] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): פסק את הגרגרת ואחר כך שחט את הוושט -/
theorem pasak_then_shachat_is_nevelah : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 32b:6] (terutz, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): אלו אסורות קתני, ויש מהן נבלות, ויש מהן טרפות -/
theorem rava_nevelah_and_treifah_both_forbidden : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_32b

namespace Daf_33b
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 33b:1] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מטמא את הקדש, ופוסל את התרומה, ומותר בחולין -/
theorem chullin_33b_sheni_affects_kodesh_terumah_not_chullin : transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 33b:6] (terutz, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): תחלות – אף לחולין, שניות – לתרומה אין, לחולין – לא -/
theorem chullin_33b_first_hands_chullin_second_hands_terumah_only : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 33b:7] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ידיו תחלות, דברי רבי עקיבא, וחכמים אומרים: ידיו שניות -/
theorem chullin_33b_akiva_vs_sages_hands_degree_differs_for_chullin : transmitTumah TumahLevel.rishon PurityTarget.chullinFood ≠ transmitTumah TumahLevel.sheni PurityTarget.chullinFood := by decide +kernel

end Daf_33b

namespace Daf_34a
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 34a:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): אלא אפילו חולין שנעשו על טהרת תרומה נמי אית בהו שלישי -/
theorem terumah_level_has_shlishi_chullin_does_not : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 34a:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לא מיבעיא חולין שנעשו על טהרת קדש דחמירי דאית בהו שלישי -/
theorem kodesh_level_has_shlishi_and_revii : transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 34a:8] (machloket, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): לדבריך שאתה אומר על ראשון שני -/
theorem rishon_makes_sheni : transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni := by decide +kernel

end Daf_34a

namespace Daf_34b
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 34b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): שלישי שני לקדש, ואין שני לתרומה -/
theorem chullin_34b_third_kodesh_not_terumah : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 34b:9] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הראשון שבחולין טמא ומטמא -/
theorem chullin_34b_chullin_chain_ends_at_sheni : transmitTumah TumahLevel.av PurityTarget.chullinFood = TumahLevel.rishon ∧ transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 34b:6] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): נפסל גופו מלאכול בתרומה -/
theorem chullin_34b_terumah_reaches_shlishi : transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood ≠ TumahLevel.tahor := by decide +kernel

end Daf_34b

namespace Daf_35a
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 35a:2] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): האוכל שלישי של תרומה עצמה -/
theorem terumah_third_degree_chain : transmitTumah TumahLevel.rishon PurityTarget.terumahFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.terumahFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 35a:4] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שאין לך דבר שעושה רביעי בקדש -/
theorem chullin_stops_but_kodesh_reaches_revii : transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.sheni PurityTarget.kodeshFood = TumahLevel.shlishi ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii := by decide +kernel

/-- [Chullin 35a:5] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שלישי – שני לקדש, ואין שני לתרומה -/
theorem shlishi_affects_kodesh_not_terumah : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor ∧ transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood ≠ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood := by decide +kernel

end Daf_35a

namespace Daf_35b
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 35b:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ופוסל אוכלי תרומה -/
theorem chullin_sheni_disqualifies_terumah : transmitTumah (transmitTumah TumahLevel.rishon PurityTarget.chullinFood) PurityTarget.terumahFood = TumahLevel.shlishi := by decide +kernel

/-- [Chullin 35b:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): והשלישי מטמא משקה קדש, ופוסל אוכלי קדש -/
theorem shlishi_disqualifies_kodesh_revii : transmitTumah TumahLevel.shlishi PurityTarget.kodeshFood = TumahLevel.revii ∧ transmitTumah TumahLevel.shlishi PurityTarget.terumahFood = TumahLevel.tahor := by decide +kernel

/-- [Chullin 35b:4] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): השני שבחולין מטמא משקה חולין -/
theorem chullin_sheni_is_terminal : transmitTumah TumahLevel.rishon PurityTarget.chullinFood = TumahLevel.sheni ∧ transmitTumah TumahLevel.sheni PurityTarget.chullinFood = TumahLevel.tahor := by decide +kernel

end Daf_35b

namespace Daf_37a
open Talmud.Semantics.Deontic

/-- [Chullin 37a:11] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): יבא איסור נבלה ויחול על איסור חלב -/
theorem nevelah_chal_al_chelev_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 37a:11] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): יבא איסור טרפה ויחול על איסור חלב -/
theorem terefah_chal_al_chelev_kolel : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Chullin 37a:5] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מכלל דמסוכנת שריא -/
theorem mesukenet_permitted_first_then_prohibited : prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.permitted LayerMechanism.plain = false := by decide +kernel

end Daf_37a

namespace Daf_40a
open Talmud.Semantics.Deontic

/-- [Chullin 40a:5] (mishnah, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): השוחט חטאת בשבת בחוץ לעבודה זרה -/
theorem chullin_40a_three_chataot_batachat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Chullin 40a:5] (kushya, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): כיון ששחט בה סימן אחד אסרה -/
theorem chullin_40a_huna_objection_plain_layer_fails : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 40a:4] (memra, kernel=Deontic, app_votes=2/3, stmt_votes=1/3): עשה בה מעשה – אסרה -/
theorem chullin_40a_action_forbids_permitted_animal : prohibitionTakesEffect LayeringShitta.chachamim Severity.permitted Severity.torahCapital LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahCapital LayerMechanism.plain = true := by decide +kernel

end Daf_40a

namespace Daf_40b
open Talmud.Semantics.Deontic

/-- [Chullin 40b:1] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דכולהו בהדי הדדי קאתי -/
theorem chullin_40b_simultaneous_prohibitions_all_shittot : prohibitionTakesEffect .rShimon .torahCapital .torahKaret .batAchat = true ∧ prohibitionTakesEffect .chachamim .torahCapital .torahKaret .batAchat = true ∧ prohibitionTakesEffect .rYosi .torahCapital .torahKaret .batAchat = true := by decide +kernel

/-- [Chullin 40b:5] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דכולהו בהדי הדדי קאתיין -/
theorem chullin_40b_half_windpipe_simultaneous_not_plain : prohibitionTakesEffect .rShimon .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .batAchat = true := by decide +kernel

/-- [Chullin 40b:10] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): חייב שלש חטאות -/
theorem chullin_40b_three_chattat_batAchat_vs_plain : prohibitionTakesEffect .rShimon .permitted .torahCapital .plain = true ∧ prohibitionTakesEffect .rShimon .torahCapital .torahKaret .batAchat = true ∧ prohibitionTakesEffect .rShimon .torahCapital .torahKaret .plain = false := by decide +kernel

end Daf_40b

namespace Daf_42a
open Talmud.Semantics.Kashrut

/-- [Chullin 42a:3] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): אלו טרפות בבהמה -/
theorem treifah_mammal_not_kosher : evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 42a:5] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): זה הכלל: כל שאין כמוה חיה – טרפה -/
theorem treifah_flips_kosher_meat : evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.kosherMeat ∧ evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 42a:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): אלו שמונה עשרה טרפות שנאמרו למשה מסיני -/
theorem any_treifah_mammal_not_kosher : ∀ f : FoodItem, f.kind = FoodKind.landMammal → f.isTreifah = true → evaluateFoodKosher f = DietaryStatus.notKosherTorah := by intro f hk ht; simp [evaluateFoodKosher, hk, ht]

end Daf_42a

namespace Daf_46b
open Talmud.Semantics.Kashrut

/-- [Chullin 46b:5] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): האי ריאה דאיגליד כאהינא סומקא – כשרה -/
theorem congealed_lung_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 46b:5] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): ריאה שהאדימה מקצתה – כשרה, כולה – טרפה -/
theorem fully_red_lung_treifah : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = .notKosherTorah := by decide +kernel

/-- [Chullin 46b:3] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): אי מבצבצא – טרפה, ואי לא – כשרה -/
theorem treifah_mammal_never_kosher : ∀ f : FoodItem, f.kind = .landMammal → f.isTreifah = true → evaluateFoodKosher f = .notKosherTorah := by intro f hk ht; simp [evaluateFoodKosher, hk, ht]

end Daf_46b

namespace Daf_56a
open Talmud.Semantics.Kashrut

/-- [Chullin 56a:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): דרסה וטרפה בכותל או שריצצתה בהמה ומפרכסת, ושהתה מעת לעת ושחטה – כשרה -/
theorem chullin_56a_bird_valid_shechita_kosher : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 56a:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ואלו טרפות בעוף: נקובת הוושט, ופסוקת הגרגרת -/
theorem chullin_56a_bird_treifah_not_kosher : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 56a:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ושהתה מעת לעת ושחטה – כשרה -/
theorem chullin_56a_bird_no_shechita_not_kosher : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, true⟩ = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ ≠ DietaryStatus.notKosherTorah := by decide +kernel

end Daf_56a

namespace Daf_56b
open Talmud.Semantics.Kashrut

/-- [Chullin 56b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): בידוע שנפלה לאור, ונחמרו בני מעיים, וטרפה -/
theorem greenedLiverBirdTreifahNotKosher : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ = .notKosherTorah := by decide +kernel

/-- [Chullin 56b:9] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ואלו כשרות בעוף -/
theorem kosherBirdNonTreifahIsMeat : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 56b:13] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לא שנו אלא שלא היפך בהן -/
theorem treifahFlagChangesBirdStatus : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ ≠ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ := by decide +kernel

end Daf_56b

namespace Daf_57b
open Talmud.Semantics.Kashrut

/-- [Chullin 57b:1] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): שמוטת ירך בעוף כשירה -/
theorem shemuta_yerech_kosher_view : evaluateFoodKosher ⟨FoodKind.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 57b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): שמוטת ירך בעוף טרפה -/
theorem shemuta_yerech_treifah_view : evaluateFoodKosher ⟨FoodKind.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 57b:7] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): והלא הלכה רווחת בישראל: שמוטת ירך בעוף טרפה -/
theorem bird_kosher_iff_not_treifah : ∀ b : Bool, (evaluateFoodKosher ⟨FoodKind.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, b, true⟩ = DietaryStatus.kosherMeat ↔ b = false) := by decide +kernel

end Daf_57b

namespace Daf_58b
open Talmud.Semantics.Kashrut

/-- [Chullin 58b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אבל חסר ויתר ברגל – טרפה נמי הויא -/
theorem extra_limb_in_leg_treifah_not_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 58b:13] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אחוזת הדם, והמעושנת, והמצוננת -/
theorem mishnah_listed_conditions_not_treifah_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 58b:8] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): על שני בני מעים היוצאין מן הבהמה כאחד, שהיא טרפה, וכנגדן בעוף – כשרה -/
theorem two_intestines_animal_treifah_bird_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

end Daf_58b

namespace Daf_59a
open Talmud.Semantics.Kashrut

/-- [Chullin 59a:7] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל שיש לו סנפיר וקשקשת -/
theorem fish_kosher_iff_fins_and_scales : ∀ s : FishSigns, fishSpeciesKosher s = true ↔ (s.hasFins = true ∧ s.hasScales = true) := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- [Chullin 59a:8] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל בהמה מפרסת פרסה -/
theorem mammal_needs_both_signs : mammalSpeciesKosher ⟨true, false⟩ = false ∧ mammalSpeciesKosher ⟨false, true⟩ = false ∧ mammalSpeciesKosher ⟨true, true⟩ = true := by decide +kernel

/-- [Chullin 59a:12] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ואת הגמל כי מעלה גרה הוא -/
theorem camel_cud_without_hooves_not_kosher : evaluateFoodKosher ⟨.landMammal, ⟨false, true⟩, ⟨false, false⟩, false, true, false, true⟩ = .notKosherTorah := by decide +kernel

/-- [Chullin 59a:14] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ואת החזיר כי מפריס פרסה הוא -/
theorem pig_hooves_without_cud_not_kosher : evaluateFoodKosher ⟨.landMammal, ⟨true, false⟩, ⟨false, false⟩, false, true, false, true⟩ = .notKosherTorah := by decide +kernel

end Daf_59a

namespace Daf_59b
open Talmud.Semantics.Kashrut

/-- [Chullin 59b:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): אלו הן סימני חיה שחלבה מותר -/
theorem milk_of_animal_with_both_signs_is_dairy : evaluateFoodKosher ⟨FoodKind.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.kosherDairy := by decide +kernel

/-- [Chullin 59b:3] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): והרי עז, דיש לו קרנים וטלפים, וחלבו אסור -/
theorem milk_with_only_one_sign_is_forbidden : evaluateFoodKosher ⟨FoodKind.milkOfAnimal, ⟨true, false⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_59b

namespace Daf_62b
open Talmud.Semantics.Kashrut

/-- [Chullin 62b:7] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): תרנגולא דאגמא אסירא -/
theorem chullin_62b_bird_without_tradition_forbidden : evaluateFoodKosher { kind := FoodKind.bird, mammalSigns := ⟨false, false⟩, fishSigns := ⟨false, false⟩, kosherBirdTradition := false, validShechita := true, isTreifah := false, bloodRemoved := true } = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 62b:4] (memra, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): צרדא – שרי -/
theorem chullin_62b_bird_with_tradition_permitted : evaluateFoodKosher { kind := FoodKind.bird, mammalSigns := ⟨false, false⟩, fishSigns := ⟨false, false⟩, kosherBirdTradition := true, validShechita := true, isTreifah := false, bloodRemoved := true } = DietaryStatus.kosherMeat := by decide +kernel

end Daf_62b

namespace Daf_63b
open Talmud.Semantics.Kashrut

/-- [Chullin 63b:11] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): עוף טהור נאכל במסורת -/
theorem chullin_63b_bird_requires_tradition : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat ∧ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 63b:13] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לוקחין ביצים מן הגוים בכל מקום -/
theorem chullin_63b_egg_follows_bird_species : evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, false⟩ = DietaryStatus.kosherPareve ∧ evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 63b:15] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): סנפיר וקשקשת -/
theorem chullin_63b_fish_fins_and_scales : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = DietaryStatus.kosherPareve ∧ evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_63b

namespace Daf_64a
open Talmud.Semantics.Kashrut

/-- [Chullin 64a:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ואמר לך של עוף פלוני וטהור הוא – סמוך עליה -/
theorem egg_with_kosher_bird_tradition_pareve : evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false,false⟩, ⟨false,false⟩, true, false, false, false⟩ = DietaryStatus.kosherPareve := by decide +kernel

/-- [Chullin 64a:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): בסתמא – לא תסמוך עליה -/
theorem egg_without_tradition_not_kosher : ∀ f : FoodItem, f.kind = FoodKind.eggOfBird → f.kosherBirdTradition = false → evaluateFoodKosher f = DietaryStatus.notKosherTorah := by intro f hk ht; simp [evaluateFoodKosher, hk, ht]

/-- [Chullin 64a:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): בידוע שהיא ביצת השרץ -/
theorem insect_egg_not_kosher : evaluateFoodKosher ⟨FoodKind.insect, ⟨false,false⟩, ⟨false,false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_64a

namespace Daf_64b
open Talmud.Semantics.Kashrut

/-- [Chullin 64b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): מנין לביצת טמאה שהיא אסורה מן התורה -/
theorem chizkiya_unclean_egg_torah : evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 64b:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): גיעולי ביצים מותרות -/
theorem kosher_bird_egg_permitted : evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, false⟩ = DietaryStatus.kosherPareve := by decide +kernel

/-- [Chullin 64b:4] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): וכי בת יש לה ליענה -/
theorem egg_of_nonkosher_bird_torah_forbidden : ∀ f : FoodItem, f.kind = FoodKind.eggOfBird → f.kosherBirdTradition = false → evaluateFoodKosher f = DietaryStatus.notKosherTorah := by intro f hk hb; simp [evaluateFoodKosher, hk, hb]

end Daf_64b

namespace Daf_65a
open Talmud.Semantics.Kashrut

/-- [Chullin 65a:9] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): להביא ציפורת כרמים -/
theorem kosher_locust_is_pareve : ∀ f : FoodItem, f.kind = FoodKind.kosherLocust → evaluateFoodKosher f = DietaryStatus.kosherPareve := by intro f h; simp [evaluateFoodKosher, h]

/-- [Chullin 65a:3] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): בידוע שהוא טמא -/
theorem bird_without_tradition_not_kosher : ∀ f : FoodItem, f.kind = FoodKind.bird → f.kosherBirdTradition = false → evaluateFoodKosher f = DietaryStatus.notKosherTorah := by intro f h h2; simp [evaluateFoodKosher, h, h2]

/-- [Chullin 65a:3] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): בידוע שהוא טהור -/
theorem bird_with_tradition_and_shechita_kosher_meat : ∀ f : FoodItem, f.kind = FoodKind.bird → f.kosherBirdTradition = true → f.validShechita = true → f.isTreifah = false → f.bloodRemoved = true → evaluateFoodKosher f = DietaryStatus.kosherMeat := by intro f h h1 h2 h3 h4; simp [evaluateFoodKosher, h, h1, h2, h3, h4]

end Daf_65a

namespace Daf_66b
open Talmud.Semantics.Kashrut

/-- [Chullin 66b:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): יש לו קשקשת ויש לו סנפיר – דג טהור -/
theorem fish_fins_and_scales_kosher : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = DietaryStatus.kosherPareve := by decide +kernel

/-- [Chullin 66b:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): יש לו סנפיר ואין לו קשקשת – דג טמא -/
theorem fish_fins_without_scales_not_kosher : fishSpeciesKosher ⟨true, false⟩ = false ∧ evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 66b:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל שיש לו קשקשת יש לו סנפיר -/
theorem fish_scales_imply_fins_kosher_iff_scales : ∀ a b : Bool, (b = true → a = true) → fishSpeciesKosher ⟨a, b⟩ = b := by decide +kernel

end Daf_66b

namespace Daf_67b
open Talmud.Semantics.Kashrut

/-- [Chullin 67b:15] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לויתן דג טהור הוא -/
theorem leviathan_kosher_fish : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = .kosherPareve ∧ fishSpeciesKosher ⟨true, false⟩ = false := by decide +kernel

/-- [Chullin 67b:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ותולעת שבתמרים ושבגרוגרות -/
theorem worm_in_dates_forbidden : evaluateFoodKosher ⟨.insect, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah := by decide +kernel

/-- [Chullin 67b:13] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): בהמה בשחיטה הוא דמשתריא -/
theorem beast_needs_shechita : evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = .kosherMeat := by decide +kernel

/-- [Chullin 67b:13] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): דגים באסיפה בעלמא מישתרו -/
theorem fish_no_shechita_needed : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = .kosherPareve := by decide +kernel

end Daf_67b

namespace Daf_69b
open Talmud.Semantics.Status

/-- [Chullin 69b:12] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): קסבר למפרע קדוש -/
theorem huna_retroactive_model : violatesVow CancelMode.hatarah 2 1 = false ∧ ∀ t < 5, violatesVow CancelMode.hatarah 2 t = false := by decide +kernel

/-- [Chullin 69b:13] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): קסבר מכאן ולהבא קדוש -/
theorem rabba_prospective_model : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false := by decide +kernel

/-- [Chullin 69b:11] (machloket, kernel=Status, app_votes=2/3, stmt_votes=2/3): רב הונא אמר: קדוש, רבה אמר: אינו קדוש -/
theorem huna_rabba_models_differ : violatesVow CancelMode.hatarah 2 1 ≠ violatesVow CancelMode.hafarah 2 1 := by decide +kernel

end Daf_69b

namespace Daf_77b
open Talmud.Semantics.MetaRules

/-- [Chullin 77b:14] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רובא בר מיקדש הוא -/
theorem chullin_77b_rov_not_permitted_despite_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = false ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := false, nearestPermitted := true } = true := by decide +kernel

/-- [Chullin 77b:12] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): רוב בהמות יולדות דבר הקדוש בבכורה -/
theorem chullin_77b_rov_decides_when_not_fixed : ∀ c : EvidenceCase, c.isFixedPlace = false → permittedByEvidence EvidenceRule.standardRov c = c.majorityPermitted := by intro c h; simp [permittedByEvidence, h]

end Daf_77b

namespace Daf_80b
open Talmud.Semantics.Deontic

/-- [Chullin 80b:9] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הראשון חייב כרת, ושניהם סופגין את הארבעים -/
theorem chullin_80b_chutz_karet_and_lashes : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true ∧ Severity.rank Severity.torahKaret > Severity.rank Severity.torahSimple := by decide +kernel

/-- [Chullin 80b:2] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): קמא מיקטל קטליה, שני אמאי סופג את הארבעים -/
theorem chullin_80b_shimon_vs_chachamim_mosif : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

/-- [Chullin 80b:3] (beraita, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): הראשון כשר ופטור, והשני סופג את הארבעים, ופסול -/
theorem chullin_80b_kodashim_penim_second_lashes : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_80b

namespace Daf_85b
open Talmud.Semantics.Kashrut

/-- [Chullin 85b:2] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): טרפה בשחיטה מי מישתריא -/
theorem treifah_shechita_not_kosher : evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 85b:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): תהני ליה שחיטת אמו ולא ליבעי שחיטה -/
theorem fetus_needs_own_shechita : evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, true⟩ = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher ⟨FoodKind.landMammal, ⟨true, true⟩, ⟨false, false⟩, false, true, false, true⟩ = DietaryStatus.kosherMeat := by decide +kernel

/-- [Chullin 85b:2] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): טרפה בשחיטה מי מישתריא -/
theorem any_treifah_mammal_not_kosher : ∀ f : FoodItem, f.kind = FoodKind.landMammal → f.isTreifah = true → evaluateFoodKosher f = DietaryStatus.notKosherTorah := by intro f hk ht; simp [evaluateFoodKosher, hk, ht]

end Daf_85b

namespace Daf_89b
open Talmud.Semantics.Deontic

/-- [Chullin 89b:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דאיסור גיד ואיסור מוקדשין בהדי הדדי קאתי -/
theorem gid_mukdashin_simultaneous_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Chullin 89b:7] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): איסור מוקדשין ליכא -/
theorem plain_later_prohibition_does_not_take_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 89b:7] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואתי איסור מוקדשין וחייל אאיסור גיד -/
theorem mosif_layering_splits_shittot : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

end Daf_89b

namespace Daf_90a
open Talmud.Semantics.Deontic

/-- [Chullin 90a:2] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): אתי איסור גיד חייל עלייהו -/
theorem gid_mosif_takes_effect_on_mukdashin : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Chullin 90a:5] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קדשים דאיסור כרת -/
theorem plain_later_prohibition_fails_on_karet_object : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 90a:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הכא במבכרת עסקינן -/
theorem mevakheret_simultaneous_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

end Daf_90a

namespace Daf_95a
open Talmud.Semantics.MetaRules

/-- [Chullin 95a:7] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ובנמצא הלך אחר הרוב -/
theorem chullin_95a_found_follows_rov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true := by decide +kernel

/-- [Chullin 95a:7] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): ספקו אסור -/
theorem chullin_95a_kavua_overrides_rov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := true, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

/-- [Chullin 95a:8] (beraita, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): הלך אחר רוב טבחים -/
theorem chullin_95a_rov_not_karov : permittedByEvidence EvidenceRule.standardRov { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = true ∧ permittedByEvidence EvidenceRule.karovPriority { isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } = false := by decide +kernel

end Daf_95a

namespace Daf_97b
open Talmud.Semantics.Kashrut

/-- [Chullin 97b:1] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ואמור רבנן בששים -/
theorem chullin_97b_sixty_threshold : mixturePermitted .chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted .chachamim ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 97b:9] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): שיערו חכמים דאין נותן טעם באיסורין יותר מבצל וקפלוט -/
theorem chullin_97b_uniform_sixty_scaling : mixturePermitted .chachamim ⟨600, 10, false, false, false, false, false⟩ = true ∧ mixturePermitted .chachamim ⟨599, 10, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 97b:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): גיד בששים, ואין גיד מן המנין -/
theorem chullin_97b_gid_not_counted_kachal_counted : mixturePermitted .chachamim ⟨59, 1, false, false, false, false, false⟩ = false ∧ mixturePermitted .chachamim ⟨59 + 1, 1, false, false, false, false, false⟩ = true := by decide +kernel

end Daf_97b

namespace Daf_98a
open Talmud.Semantics.Kashrut

/-- [Chullin 98a:9] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ביצה בששים – אסורה, בששים ואחת – מותרת -/
theorem egg_sixty_forbidden_sixtyone_permitted : mixturePermitted BitulShitta.chachamim ⟨59, 1, false, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Chullin 98a:2] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ביצים טהורות ששלקן עם ביצים טמאות -/
theorem impure_egg_not_kosher_equal_parts_not_nullified : evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah ∧ evaluateFoodKosher ⟨FoodKind.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, false⟩ = DietaryStatus.kosherPareve ∧ mixturePermitted BitulShitta.chachamim ⟨1, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 98a:8] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לאו אמינא לך לא תזלזל בשיעורין דרבנן -/
theorem thirty_parts_insufficient_for_nullification : mixturePermitted BitulShitta.chachamim ⟨30, 1, false, false, false, false, false⟩ = false := by decide +kernel

end Daf_98a

namespace Daf_98b
open Talmud.Semantics.Kashrut

/-- [Chullin 98b:7] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): לא נצרכא אלא לרבי יהודה, דאמר מין במינו לא בטיל -/
theorem yehudah_min_bemino_no_bitul : mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true := by decide +kernel

/-- [Chullin 98b:5] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): בשר ועצמות בהדי בשר ועצמות משערינן -/
theorem shishim_threshold_boundary : mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 98b:7] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): קא משמע לן דהכא בטיל -/
theorem different_species_both_shittot_agree : mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

end Daf_98b

namespace Daf_99a
open Talmud.Semantics.Kashrut

/-- [Chullin 99a:9] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): אין בהן להעלות במאה ואחד, אלא במאי? לאו בששים? -/
theorem chullin_99a_shishim_threshold : mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.chachamim ⟨59, 1, false, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 99a:6] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): להחמיר – מין ומינו, להקל ולהחמיר – מין ושאינו מינו -/
theorem chullin_99a_min_bemino_vs_different : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.rYehudah ⟨1000, 1, false, false, false, false, false⟩ = true := by decide +kernel

/-- [Chullin 99a:6] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): להחמיר – מין ומינו, להקל ולהחמיר – מין ושאינו מינו -/
theorem chullin_99a_same_species_dispute : mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false := by decide +kernel

end Daf_99a

namespace Daf_99b
open Talmud.Semantics.Kashrut

/-- [Chullin 99b:7] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): והאמר רבי יהודה: מין במינו לא בטיל -/
theorem rYehudah_min_bemino_never_nullifies : mixturePermitted BitulShitta.rYehudah ⟨1000, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 99b:7] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): והאמר רבי יהודה: מין במינו לא בטיל -/
theorem min_bemino_dispute_at_sixty : mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 99b:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): לא כל השיעורין שוין -/
theorem chachamim_shishim_threshold_sharp : mixturePermitted BitulShitta.chachamim ⟨59, 1, false, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ = true := by decide +kernel

end Daf_99b

namespace Daf_100a
open Talmud.Semantics.Kashrut

/-- [Chullin 100a:1] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): בריה שאני -/
theorem beriah_not_nullified_even_in_large_majority : mixturePermitted BitulShitta.chachamim (⟨1000, 1, false, true, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim (⟨1000, 1, false, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

/-- [Chullin 100a:2] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ותבטיל ברובא -/
theorem ordinary_piece_nullified_at_sixty_but_not_fiftynine : mixturePermitted BitulShitta.chachamim (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted BitulShitta.chachamim (⟨59, 1, false, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

/-- [Chullin 100a:8] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כרבי יהודה, דאמר מין במינו לא בטיל -/
theorem min_bemino_rYehudah_vs_chachamim : mixturePermitted BitulShitta.rYehudah (⟨600, 1, true, false, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim (⟨600, 1, true, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

end Daf_100a

namespace Daf_100b
open Talmud.Semantics.Deontic

/-- [Chullin 100b:7] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבי יהודה מחייב שתים, ורבי שמעון פוטר -/
theorem chullin_100b_yehuda_shimon_gid_tamei : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Chullin 100b:8] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאיסור גיד ואיסור טומאה בהדי הדדי קאתי -/
theorem chullin_100b_bahadei_hadadei_bat_achat : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

/-- [Chullin 100b:12] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אלמא איסור טומאה קדים -/
theorem chullin_100b_plain_sequential_fails : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 100b:13] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אף על גב דאיסור טומאה קדים, אתי איסור גיד חייל עליה -/
theorem chullin_100b_mosif_gid_chal : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true := by decide +kernel

end Daf_100b

namespace Daf_101a
open Talmud.Semantics.Deontic

/-- [Chullin 101a:1] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי שמעון פוטר -/
theorem rShimon_rejects_kolel_and_mosif : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = false := by decide +kernel

/-- [Chullin 101a:11] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): רבנן אית להו איסור כולל -/
theorem chachamim_accept_kolel : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = true := by decide +kernel

/-- [Chullin 101a:12] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ורבי יוסי הגלילי לית ליה איסור כולל -/
theorem rYosi_no_kolel : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Chullin 101a:13] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): באיסור קל יבא איסור חמור יחול על איסור קל -/
theorem rYosi_heavy_on_light_mosif : prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahKaret LayerMechanism.mosif = true := by decide +kernel

end Daf_101a

namespace Daf_101b
open Talmud.Semantics.Deontic

/-- [Chullin 101b:1] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): לית ליה איסור כולל -/
theorem kolel_shitta_split_yose_haglili : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahKaret LayerMechanism.kolel = false := by decide +kernel

/-- [Chullin 101b:2] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): אינו חייב אלא אחת -/
theorem akiva_single_liability_plain_layer : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 101b:6] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): תרוייהו בהדי הדדי קאתו -/
theorem simultaneous_arrival_bat_achat_all_shittot : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahCapital Severity.torahKaret LayerMechanism.batAchat = true := by decide +kernel

end Daf_101b

namespace Daf_102a
open Talmud.Semantics.Deontic

/-- [Chullin 102a:3] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ליתי איסור אבר ליחול על איסור טומאה -/
theorem chullin_102a_ever_on_tumah_mosif : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .mosif = true ∧ prohibitionTakesEffect .rYosi .torahSimple .torahSimple .mosif = true ∧ prohibitionTakesEffect .rShimon .torahSimple .torahSimple .mosif = false := by decide +kernel

/-- [Chullin 102a:4] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): וכי איצטריך קרא לרבי אלעזר -/
theorem chullin_102a_plain_layer_needs_verse : prohibitionTakesEffect .chachamim .torahSimple .torahSimple .plain = false ∧ prohibitionTakesEffect .chachamim .torahSimple .torahSimple .batAchat = true ∧ prohibitionTakesEffect .rShimon .torahSimple .torahSimple .plain = false := by decide +kernel

end Daf_102a

namespace Daf_103a
open Talmud.Semantics.Deontic

/-- [Chullin 103a:1] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי יוחנן אמר: חייב שתים, ורבי שמעון בן לקיש אמר: אינו חייב אלא אחת -/
theorem chullin_103a_yochanan_vs_lakish_count : (1 + (if prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat then 1 else 0) = 2) ∧ (1 + (if prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain then 1 else 0) = 1) := by decide +kernel

/-- [Chullin 103a:4] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): ואיסור טרפה ואיסור אבר בהדי הדדי קאתו -/
theorem chullin_103a_terefah_ever_simultaneous : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 103a:6] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): מר סבר אתי איסור אבר חייל אאיסור טרפה -/
theorem chullin_103a_ever_on_terefah_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false := by decide +kernel

/-- [Chullin 103a:12] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דאיסור חלב ואיסור אבר ואיסור טרפה בהדי הדדי קאתו -/
theorem chullin_103a_chelev_three_simultaneous : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.batAchat = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

end Daf_103a

namespace Daf_103b
open Talmud.Semantics.Kashrut

/-- [Chullin 103b:16] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כל הבשר אסור לבשל בחלב -/
theorem domesticated_meat_cooking_forbidden_torah : ∀ s : MeatMilkShitta, evaluateMeatMilk s MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by intro s; cases s <;> rfl

/-- [Chullin 103b:16] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): חוץ מבשר דגים וחגבים -/
theorem fish_permitted_with_milk_all_actions : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.fish a = MeatMilkVerdict.permitted := by intro s a; cases s <;> cases a <;> rfl

/-- [Chullin 103b:16] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חוץ מבשר דגים וחגבים -/
theorem kosher_locust_is_pareve : evaluateFoodKosher (⟨FoodKind.kosherLocust, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ : FoodItem) = DietaryStatus.kosherPareve := by decide +kernel

end Daf_103b

namespace Daf_104a
open Talmud.Semantics.Kashrut

/-- [Chullin 104a:7] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): חוץ מבשר דגים וחגבים -/
theorem fish_meat_milk_always_permitted : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.fish a = MeatMilkVerdict.permitted := by intro s a; cases s <;> cases a <;> rfl

/-- [Chullin 104a:7] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): מהן מדברי תורה ומהן מדברי סופרים -/
theorem rav_ashi_torah_and_rabbinic_split : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.wildMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic := by decide +kernel

/-- [Chullin 104a:8] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אכילה גופה גזירה -/
theorem rabbinic_poultry_eating_not_torah_and_cooking_permitted : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating ≠ MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.cooking = MeatMilkVerdict.permitted := by decide +kernel

end Daf_104a

namespace Daf_104b
open Talmud.Semantics.Kashrut

/-- [Chullin 104b:3] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ומיכל בשר בחלב דאורייתא -/
theorem chullin_104b_domesticated_meat_milk_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.rYosiHaGelili MeatSource.domesticatedMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 104b:12] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): עוף וגבינה – אין, בשר וגבינה – לא -/
theorem chullin_104b_poultry_vs_meat_with_cheese : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating ≠ MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 104b:6] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): העוף עולה עם הגבינה על השולחן -/
theorem chullin_104b_poultry_cheese_shitta_dispute : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating ≠ evaluateMeatMilk MeatMilkShitta.rYosiHaGelili MeatSource.poultry MeatMilkAction.eating := by decide +kernel

end Daf_104b

namespace Daf_108a
open Talmud.Semantics.Kashrut

/-- [Chullin 108a:2] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אם יש בה בנותן טעם באותה חתיכה -/
theorem chullin_108a_nosen_taam_threshold : mixturePermitted BitulShitta.chachamim (⟨59, 1, false, false, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

/-- [Chullin 108a:7] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): דאמר מין במינו לא בטיל -/
theorem chullin_108a_min_bemino_rYehudah : mixturePermitted BitulShitta.rYehudah (⟨100, 1, true, false, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted BitulShitta.chachamim (⟨100, 1, true, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

/-- [Chullin 108a:5] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): דרך בשול אסרה תורה -/
theorem chullin_108a_derech_bishul_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.wildMammal MeatMilkAction.cooking = MeatMilkVerdict.permitted := by decide +kernel

end Daf_108a

namespace Daf_108b
open Talmud.Semantics.Kashrut

/-- [Chullin 108b:2] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): גדי אסרה תורה -/
theorem gedi_asra_torah_domesticated : evaluateMeatMilk .chachamim .domesticatedMammal .cooking = .forbiddenTorah ∧ evaluateMeatMilk .chachamim .domesticatedMammal .eating = .forbiddenTorah ∧ evaluateMeatMilk .chachamim .domesticatedMammal .derivingBenefit = .forbiddenTorah := by decide +kernel

/-- [Chullin 108b:9] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ואוסרת כל החתיכות כולן מפני שהן מינה -/
theorem rYehudah_min_bemino_vs_chachamim : mixturePermitted .rYehudah (⟨100, 1, true, false, false, false, false⟩ : MixtureCase) = false ∧ mixturePermitted .chachamim (⟨100, 1, true, false, false, false, false⟩ : MixtureCase) = true := by decide +kernel

/-- [Chullin 108b:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): עד שתתן טעם ברוטב ובקיפה ובחתיכות -/
theorem chachamim_sixty_threshold : mixturePermitted .chachamim (⟨60, 1, false, false, false, false, false⟩ : MixtureCase) = true ∧ mixturePermitted .chachamim (⟨59, 1, false, false, false, false, false⟩ : MixtureCase) = false := by decide +kernel

end Daf_108b

namespace Daf_109a
open Talmud.Semantics.Kashrut

/-- [Chullin 109a:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ורבי יהודה לטעמיה דאמר: מין במינו לא בטיל -/
theorem rYehudah_min_bemino_not_nullified : mixturePermitted BitulShitta.rYehudah ⟨600, 1, true, false, false, false, false⟩ = false := by decide +kernel

/-- [Chullin 109a:6] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ורבנן לטעמייהו דאמרי: מין במינו בטיל -/
theorem rabbanan_min_bemino_nullified : mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true := by decide +kernel

/-- [Chullin 109a:6] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): והכא במין במינו קא מיפלגי -/
theorem min_bemino_machloket_only_same_species : mixturePermitted BitulShitta.rYehudah ⟨60, 1, true, false, false, false, false⟩ = false ∧ mixturePermitted BitulShitta.chachamim ⟨60, 1, true, false, false, false, false⟩ = true ∧ mixturePermitted BitulShitta.rYehudah ⟨60, 1, false, false, false, false, false⟩ = mixturePermitted BitulShitta.chachamim ⟨60, 1, false, false, false, false, false⟩ := by decide +kernel

end Daf_109a

namespace Daf_109b
open Talmud.Semantics.Kashrut

/-- [Chullin 109b:9] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): קבה שבשלה בחלבה – אסור -/
theorem kiva_cooked_in_milk_forbidden_torah : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.domesticatedMammal a = MeatMilkVerdict.forbiddenTorah := by intro s a; rfl

/-- [Chullin 109b:5] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אינו עובר עליו, ואסור -/
theorem forbidden_but_not_torah_transgression : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating ≠ MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 109b:14] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): בעינן למיכל בשרא בחלבא -/
theorem fish_and_pareve_permitted_with_milk : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.fish a = MeatMilkVerdict.permitted ∧ evaluateMeatMilk s MeatSource.pareve a = MeatMilkVerdict.permitted := by intro s a; exact ⟨rfl, rfl⟩

end Daf_109b

namespace Daf_110a
open Talmud.Semantics.Kashrut

/-- [Chullin 110a:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): לא גמירי דבשר בחלב אסור -/
theorem chullin_110a_cooking_domesticated_forbidden_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 110a:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): ריבעא דבשרא כמה חלבא בעי לבשולי -/
theorem chullin_110a_cooking_domesticated_all_shittot : ∀ s : MeatMilkShitta, evaluateMeatMilk s MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by intro s; cases s <;> rfl

/-- [Chullin 110a:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): שבשלה בחלבה – אסורה -/
theorem chullin_110a_domesticated_never_permitted : ∀ a : MeatMilkAction, evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal a ≠ MeatMilkVerdict.permitted := by intro a; cases a <;> decide

end Daf_110a

namespace Daf_113a
open Talmud.Semantics.Kashrut

/-- [Chullin 113a:18] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): בשר בהמה טהורה בחלב בהמה טהורה – אסור לבשל ואסור בהנאה -/
theorem chullin_113a_domesticated_meat_milk_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.derivingBenefit = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 113a:18] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): רבי עקיבא אומר: חיה ועוף אינם מן התורה -/
theorem chullin_113a_wild_not_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.wildMammal MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.wildMammal MeatMilkAction.cooking = MeatMilkVerdict.permitted := by decide +kernel

/-- [Chullin 113a:19] (machloket, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): עוף שאסור משום נבלה, יכול יהא אסור לבשל בחלב -/
theorem chullin_113a_poultry_yosi_vs_chachamim : evaluateMeatMilk MeatMilkShitta.rYosiHaGelili MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.permitted ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating = MeatMilkVerdict.forbiddenRabbinic := by decide +kernel

/-- [Chullin 113a:16] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): המעלה את העוף עם הגבינה על השלחן – אינו עובר בלא תעשה -/
theorem chullin_113a_poultry_cooking_permitted_not_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.cooking = MeatMilkVerdict.permitted ∧ evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.poultry MeatMilkAction.eating ≠ MeatMilkVerdict.forbiddenTorah := by decide +kernel

end Daf_113a

namespace Daf_113b
open Talmud.Semantics.Deontic

/-- [Chullin 113b:13] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): דמאן דאמר לוקה קסבר: איסור חל על איסור -/
theorem chullin_113b_issur_chal_dispute : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

/-- [Chullin 113b:14] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): לא, דכולי עלמא אין איסור חל על איסור -/
theorem chullin_113b_plain_layer_never_takes_effect : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 113b:12] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): כיון דבא לכלל אם – אסור -/
theorem chullin_113b_new_prohibition_on_permitted : prohibitionTakesEffect LayeringShitta.rShimon Severity.permitted Severity.torahSimple LayerMechanism.plain = true := by decide +kernel

end Daf_113b

namespace Daf_114a
open Talmud.Semantics.Deontic

/-- [Chullin 114a:2] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דהא אין איסור חל על איסור -/
theorem chullin_114a_no_layering_strict : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = false ∧ prohibitionTakesEffect LayeringShitta.rShimon Severity.torahSimple Severity.torahSimple LayerMechanism.batAchat = true := by decide +kernel

/-- [Chullin 114a:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): האי תנא סבר איסור חל על איסור -/
theorem chullin_114a_tanna_allows_layering : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 114a:5] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): הפגול, והנותר, והטמא, שבשלן בחלב -/
theorem chullin_114a_pigul_milk_dispute : prohibitionTakesEffect LayeringShitta.rShimon Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.rYosi Severity.torahKaret Severity.torahSimple LayerMechanism.kolel = false := by decide +kernel

end Daf_114a

namespace Daf_115a
open Talmud.Semantics.Kashrut

/-- [Chullin 115a:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אמר ריש לקיש: מנין לבשר בחלב שאסור? -/
theorem chullin_115a_reish_lakish_cooking_domesticated_torah : evaluateMeatMilk MeatMilkShitta.chachamim MeatSource.domesticatedMammal MeatMilkAction.cooking = MeatMilkVerdict.forbiddenTorah := by decide +kernel

/-- [Chullin 115a:10] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): זה בשר בחלב -/
theorem chullin_115a_domesticated_meat_milk_torah_all : ∀ (s : MeatMilkShitta) (a : MeatMilkAction), evaluateMeatMilk s MeatSource.domesticatedMammal a = MeatMilkVerdict.forbiddenTorah := by intro s a; cases s <;> cases a <;> rfl

end Daf_115a

namespace Daf_116a
open Talmud.Semantics.Deontic

/-- [Chullin 116a:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קסבר רבי עקיבא: איסור חל על איסור -/
theorem akiva_issur_chal_al_issur_kolel_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 116a:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): הוסיף – אין, לא הוסיף – לא -/
theorem kilayim_added_forbids_not_added_does_not : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 116a:12] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי יוסי הגלילי סבר חיה דאורייתא, ורבי עקיבא סבר חיה דרבנן -/
theorem chayah_torah_stricter_than_rabbinic : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple := by decide +kernel

end Daf_116a

namespace Daf_116b
open Talmud.Semantics.Kashrut

/-- [Chullin 116b:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): כשרה שינקה מן הטרפה – קבתה אסורה -/
theorem milk_of_treifah_source_not_kosher : evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, true, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 116b:1] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): טרפה שינקה מן הכשרה – קבתה מותרת -/
theorem milk_of_kosher_source_is_kosher_dairy : evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.kosherDairy := by decide +kernel

/-- [Chullin 116b:3] (terutz, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חיישינן שמא ינק מן הטמאה -/
theorem milk_of_unclean_source_not_kosher : evaluateFoodKosher ⟨.milkOfAnimal, ⟨false, true⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_116b

namespace Daf_122b
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 122b:6] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): חוץ למקומו – פסול, ואין בו כרת -/
theorem olah_skin_outside_place_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } = KorbanVerdict.invalidPasul := by decide +kernel

/-- [Chullin 122b:8] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem olah_skin_outside_time_pigul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Chullin 122b:6] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): חוץ לזמנו – פיגול, וחייבין עליו כרת -/
theorem olah_place_vs_time_intent_distinct : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := false, wrongPlaceIntentChutsLimkomo := true } ≠ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } := by decide +kernel

end Daf_122b

namespace Daf_129a
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 129a:5] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הרי מטמא טומאה חמורה אגב אביו -/
theorem chullin_129a_severe_tumah_from_father : ∀ t : PurityTarget, Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot t = Talmud.Semantics.TempleAndPurity.TumahLevel.av := by intro t; cases t <;> rfl

/-- [Chullin 129a:16] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מטמא טומאת אכלין במקומן -/
theorem chullin_129a_food_tumah_steps_down : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.rishon Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.sheni ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.sheni Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.tahor := by decide +kernel

/-- [Chullin 129a:8] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מצינו לאכלין שמטמאין טומאה חמורה -/
theorem chullin_129a_food_severe_only_from_aviavot : Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.aviAvot Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.av ∧ Talmud.Semantics.TempleAndPurity.transmitTumah Talmud.Semantics.TempleAndPurity.TumahLevel.av Talmud.Semantics.TempleAndPurity.PurityTarget.chullinFood = Talmud.Semantics.TempleAndPurity.TumahLevel.rishon := by decide +kernel

end Daf_129a

namespace Daf_135b
open Talmud.Semantics.Status

/-- [Chullin 135b:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): דמר סבר יש ברירה, ומר סבר אין ברירה -/
theorem chullin_135b_yesh_vs_ein_bereirah_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah := by decide +kernel

/-- [Chullin 135b:3] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ישראל וגוי שלקחו שדה בשותפות -/
theorem chullin_135b_ein_bereirah_rabbinic_only : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Chullin 135b:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבן שמעון בן גמליאל אומר: של ישראל חייב, ושל גוי פטור -/
theorem chullin_135b_never_bereirah_strictest : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_135b

namespace Daf_136a
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 136a:18] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=3/3): מה תרומה, בארץ – אין, בחוצה לארץ – לא -/
theorem terumah_not_obligated_outside_land : ∀ p : ProduceCase, p.inLandOfIsrael = false → obligatedInTerumahMaaser p = false := by intro p h; unfold obligatedInTerumahMaaser; simp [h]

/-- [Chullin 136a:17] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): אי מה תרומה, בארץ – אין, בחוצה לארץ – לא -/
theorem fully_qualified_produce_exempt_outside_land : obligatedInTerumahMaaser ({ inLandOfIsrael := false, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } : ProduceCase) = false := by decide +kernel

/-- [Chullin 136a:17] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): מתנות אין נוהגין אלא בארץ -/
theorem fully_qualified_produce_obligated_in_land : obligatedInTerumahMaaser ({ inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } : ProduceCase) = true := by decide +kernel

end Daf_136a

namespace Daf_136b
open Talmud.Semantics.TempleAndPurity

/-- [Chullin 136b:16] (kushya, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): מה תרומה: בארץ – אין, בחוצה לארץ – לא -/
theorem terumah_land_contrast_chullin_136b : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := false, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = false := by decide +kernel

/-- [Chullin 136b:11] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): רבי אלעאי אומר: ראשית הגז אינו נוהג אלא בארץ -/
theorem terumah_requires_land_chullin_136b : ∀ p : ProduceCase, obligatedInTerumahMaaser p = true → p.inLandOfIsrael = true := by intro p h; cases p with | mk a b c d e f => cases a <;> first | rfl | (simp [obligatedInTerumahMaaser] at h)

end Daf_136b

namespace Daf_138b
open Talmud.Semantics.Mitzvot

/-- [Chullin 138b:3] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): שילוח הקן נוהג בארץ ובחוצה לארץ -/
theorem shiluach_hakan_land_and_diaspora : ∀ b : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.kashrut, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := b, templeStanding := true } = true := by decide +kernel

/-- [Chullin 138b:3] (mishnah, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): בפני הבית ושלא בפני הבית -/
theorem shiluach_hakan_with_or_without_temple : ∀ b : Bool, mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.kashrut, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := false, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := b } = true := by decide +kernel

/-- [Chullin 138b:5] (machloket, kernel=Mitzvot, app_votes=3/3, stmt_votes=1/3): ראשית הגז אינו נוהג אלא בארץ -/
theorem rishit_hagez_only_in_land_per_elai : mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := false, templeStanding := true } = false ∧ mitzvahObligates { polarity := MitzvahPolarity.positive, domain := MitzvahDomain.agriculture, timeBound := false, womenExplicitlyIncluded := false, requiresLandOfIsrael := true, requiresTemple := false, kohanimOnly := false, penalty := PenaltyGrade.none } { isAdult := true, isWoman := false, isKohen := false, inLandOfIsrael := true, templeStanding := true } = true := by decide +kernel

end Daf_138b

namespace Daf_140a
open Talmud.Semantics.Kashrut

/-- [Chullin 140a:2] (beraita, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): כל צפור טהורה -/
theorem treifah_bird_forbidden : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 140a:6] (terutz, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): מכלל דאיכא טרפות -/
theorem pure_bird_vs_treifah_bird : evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, false, true⟩ = DietaryStatus.kosherMeat ∧ evaluateFoodKosher ⟨.bird, ⟨false, false⟩, ⟨false, false⟩, true, true, true, true⟩ = DietaryStatus.notKosherTorah := by decide +kernel

/-- [Chullin 140a:14] (kushya, kernel=Kashrut, app_votes=2/3, stmt_votes=1/3): עוף טמא רובץ על ביצי עוף טהור -/
theorem egg_follows_bird_species : evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, false⟩ = DietaryStatus.kosherPareve ∧ evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = DietaryStatus.notKosherTorah := by decide +kernel

end Daf_140a

namespace Daf_141a
open Talmud.Semantics.Deontic

/-- [Chullin 141a:8] (kushya, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): עשה ולא תעשה הוא, ואין עשה דוחה לא תעשה ועשה -/
theorem chullin_141a_double_not_overridden : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.torahDouble } = false := by decide +kernel

/-- [Chullin 141a:9] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=3/3): ליתי עשה ולידחי עשה -/
theorem chullin_141a_aseh_only_overrides : asehOverridesLav { simultaneous := true, canFulfillBoth := false, lavSeverity := Severity.permitted } = true := by decide +kernel

/-- [Chullin 141a:13] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): דלאו ליכא, עשה הוא דאיכא -/
theorem chullin_141a_no_lav_general : ∀ c : OverrideCase, c.lavSeverity = Severity.permitted → c.simultaneous = true → c.canFulfillBoth = false → asehOverridesLav c = true := by intro c h1 h2 h3; simp [asehOverridesLav, h1, h2, h3]

end Daf_141a

end Talmud.Semantics.Corpus.Chullin
