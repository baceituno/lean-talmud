import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Bekhorot.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 9 | Verified theorems: 25 -/

namespace Talmud.Semantics.Corpus.Bekhorot

namespace Daf_6b
open Talmud.Semantics.Kashrut

/-- [Bekhorot 6b:6] (kushya, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): חלב דבהמה טמאה שרי -/
theorem camel_milk_not_kosher : evaluateFoodKosher ⟨.milkOfAnimal, ⟨false, true⟩, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah := by decide +kernel

/-- [Bekhorot 6b:11] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=3/3): וחלב דבהמה טהורה מנלן דשרי -/
theorem kosher_mammal_milk_dairy : evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, false⟩ = .kosherDairy := by decide +kernel

/-- [Bekhorot 6b:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): חד לאסור עצמו, וחד לאסור חלבו -/
theorem nonkosher_species_milk_forbidden : ∀ s : MammalSigns, mammalSpeciesKosher s = false → evaluateFoodKosher ⟨.milkOfAnimal, s, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah := by rintro ⟨a, b⟩ h; cases a <;> cases b <;> simp_all [evaluateFoodKosher, mammalSpeciesKosher]

end Daf_6b

namespace Daf_7a
open Talmud.Semantics.Kashrut

/-- [Bekhorot 7a:24] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): שהיוצא מן הטמא — טמא, והיוצא מן הטהור — טהור -/
theorem bekhorot_7a_yotzei_follows_source : evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, false⟩, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, false⟩ = .kosherDairy := by decide +kernel

/-- [Bekhorot 7a:5] (beraita, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): אך את זה לא תאכלו ממעלי הגרה וממפריסי הפרסה -/
theorem bekhorot_7a_one_sign_not_kosher_species : ∀ s : MammalSigns, s.splitHooves = true → s.chewsCud = false → mammalSpeciesKosher s = false := by intro s h1 h2; simp [mammalSpeciesKosher, h2]

end Daf_7a

namespace Daf_7b
open Talmud.Semantics.Kashrut

/-- [Bekhorot 7b:3] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): היוצא מן הטמא טמא, והיוצא מן הטהור טהור -/
theorem bekhorot_7b_yotzei_milk_follows_source : evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, false⟩, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.milkOfAnimal, ⟨true, true⟩, ⟨false, false⟩, false, false, false, false⟩ = .kosherDairy := by decide +kernel

/-- [Bekhorot 7b:15] (mishnah, kernel=Kashrut, app_votes=3/3, stmt_votes=1/3): דג טמא שבלע דג טהור, מותר באכילה -/
theorem bekhorot_7b_swallowed_fish_status : evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, true⟩, false, false, false, false⟩ = .kosherPareve ∧ evaluateFoodKosher ⟨.fish, ⟨false, false⟩, ⟨true, false⟩, false, false, false, false⟩ = .notKosherTorah := by decide +kernel

/-- [Bekhorot 7b:11] (memra, kernel=Kashrut, app_votes=3/3, stmt_votes=2/3): ביעי נינהו ואסירן -/
theorem bekhorot_7b_eggs_follow_bird_species : evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, false, false, false, false⟩ = .notKosherTorah ∧ evaluateFoodKosher ⟨.eggOfBird, ⟨false, false⟩, ⟨false, false⟩, true, false, false, false⟩ = .kosherPareve := by decide +kernel

end Daf_7b

namespace Daf_11b
open Talmud.Semantics.TempleAndPurity

/-- [Bekhorot 11b:1] (mishnah, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): ממורחין מן הגוי, מעשרן והן שלו -/
theorem bekhorot_11b_smoothed_grain_obligated : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true := by decide +kernel

/-- [Bekhorot 11b:3] (terutz, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): אלא דמרחינהו ישראל מרשות גוי -/
theorem bekhorot_11b_unfinished_not_obligated : ∀ p : ProduceCase, p.finishedProcessing = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Bekhorot 11b:3] (memra, kernel=TempleAndPurity, app_votes=2/3, stmt_votes=1/3): דאין קנין לגוי בארץ ישראל להפקיע מיד מעשר -/
theorem bekhorot_11b_outside_land_not_obligated : ∀ p : ProduceCase, p.inLandOfIsrael = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

end Daf_11b

namespace Daf_19b
open Talmud.Semantics.MetaRules

/-- [Bekhorot 19b:8] (kushya, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): הלך אחר רוב בהמות -/
theorem bekhorot_19b_rov_behemot_permits : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true := by decide +kernel

/-- [Bekhorot 19b:12] (machloket, kernel=MetaRules, app_votes=3/3, stmt_votes=2/3): זיל בתר רובא קטנים -/
theorem bekhorot_19b_rov_beats_karov_not_vice_versa : permittedByEvidence EvidenceRule.standardRov ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = true ∧ permittedByEvidence EvidenceRule.karovPriority ({ isFixedPlace := false, majorityPermitted := true, nearestPermitted := false } : EvidenceCase) = false := by decide +kernel

/-- [Bekhorot 19b:9] (terutz, kernel=MetaRules, app_votes=3/3, stmt_votes=1/3): לא אזלי רבנן בתר רובא -/
theorem bekhorot_19b_fixed_blocks_rov : ∀ (r : EvidenceRule) (c : EvidenceCase), c.isFixedPlace = true → permittedByEvidence r c = false := by intro r c h; simp [permittedByEvidence, h]

end Daf_19b

namespace Daf_25a
open Talmud.Semantics.Shabbat

/-- [Bekhorot 25a:3] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): מודה רבי שמעון בפסיק רישיה ולא ימות -/
theorem rShimon_admits_pesik_reisha : evaluateMelacha ShabbatShitta.rShimon MelachaIntent.pesikReisha false = ShabbatVerdict.torahLiable := by decide +kernel

/-- [Bekhorot 25a:5] (memra, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דבר שאין מתכוין אסור -/
theorem rav_davar_sheeino_mitkaven_assur : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

/-- [Bekhorot 25a:4] (machloket, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): רב אמר הלכה כרבי יהודה, ושמואל אמר הלכה כרבי שמעון -/
theorem rav_shmuel_davar_sheeino_mitkaven_dispute : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.davarSheinoMitkaven false ≠ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.davarSheinoMitkaven false := by decide +kernel

/-- [Bekhorot 25a:5] (terutz, kernel=Shabbat, app_votes=3/3, stmt_votes=2/3): דהוה ליה עוקר דבר מגידולו כלאחר יד -/
theorem shinui_rabbinic_both_shittot : evaluateMelacha ShabbatShitta.rYehudah MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition ∧ evaluateMelacha ShabbatShitta.rShimon MelachaIntent.shinui false = ShabbatVerdict.rabbinicProhibition := by decide +kernel

end Daf_25a

namespace Daf_39b
open Talmud.Semantics.TempleAndPurity

/-- [Bekhorot 39b:1] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): הצורם אזן הפר ואחר כך קיבל דמו — פסול -/
theorem blemished_korban_pasul_any_class : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, true, false, false⟩ = .invalidPasul ∧ evaluateKorban ⟨.kodashimKalim, .northOfAltar, true, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Bekhorot 39b:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שיהא תמים בן שנה בשעת שחיטה -/
theorem tam_required_kalim_valid_vs_blemished : evaluateKorban ⟨.kodashimKalim, .otherCourtyard, false, false, false⟩ = .valid ∧ evaluateKorban ⟨.kodashimKalim, .otherCourtyard, true, false, false⟩ = .invalidPasul := by decide +kernel

/-- [Bekhorot 39b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): שיהו כל הויותיו תם ובן שנה -/
theorem blemish_overrides_pigul : evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, false, true, false⟩ = .pigulKaret ∧ evaluateKorban ⟨.kodsheiKodashim, .northOfAltar, true, true, false⟩ = .invalidPasul := by decide +kernel

end Daf_39b

namespace Daf_46a
open Talmud.Semantics.Status

/-- [Bekhorot 46a:2] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): על דעת הרבים אין לו הפרה -/
theorem amemar_da_at_rabbim_no_hafara : ∀ c a : Nat, violatesVow CancelMode.none c a = true := by intro c a; rfl

/-- [Bekhorot 46a:2] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): אבל לדבר מצוה יש לו הפרה -/
theorem amemar_mitzvah_hafara_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 2 = false ∧ violatesVow CancelMode.none 2 2 = true := by decide +kernel

end Daf_46a

namespace Daf_57a
open Talmud.Semantics.Status

/-- [Bekhorot 57a:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ואם אמרת יש ברירה -/
theorem yesh_bereirah_works_at_all_levels : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Bekhorot 57a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): ליברור חד מינייהו לבהדי כלב ולשקול -/
theorem only_yesh_bereirah_valid_in_torah_law : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

end Daf_57a

end Talmud.Semantics.Corpus.Bekhorot
