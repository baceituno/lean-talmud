import Talmud.Semantics.Deontic
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.MetaRules

/-! Layer 2 consensus-verified halakhic theorems for Tractate Chullin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 25 | Verified theorems: 76 -/

namespace Talmud.Semantics.Corpus.Chullin

namespace Daf_5b
open Talmud.Semantics.Authority

/-- [Chullin 5b:8] (mishnah, kernel=Authority, app_votes=2/3, stmt_votes=1/3): רבן גמליאל ובית דינו נמנו על שחיטת כותי ואסרוה -/
theorem cuthi_decree_unspread_repealable : actionLawful RepealReading.strictEntrenchment ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

/-- [Chullin 5b:9] (kushya, kernel=Authority, app_votes=2/3, stmt_votes=1/3): קבלה מיניה או לא קבלה מיניה -/
theorem cuthi_decree_if_accepted_entrenched : actionLawful RepealReading.rambam ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ({ wisdom := 1, number := 1 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) = true := by decide +kernel

/-- [Chullin 5b:10] (terutz, kernel=Authority, app_votes=2/3, stmt_votes=1/3): מסתברא דשמיע להו ולא קבלוה -/
theorem cuthi_decree_heard_not_accepted_all_readings : actionLawful RepealReading.rambam ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.raavadTosafot ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.strictEntrenchment ({ wisdom := 0, number := 0 } : CourtRank) ({ source := NormSource.rabbinicGezeirah, enactingCourt := { wisdom := 5, number := 71 }, spreadToMajority := false, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

end Daf_5b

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

namespace Daf_116a
open Talmud.Semantics.Deontic

/-- [Chullin 116a:10] (memra, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): קסבר רבי עקיבא: איסור חל על איסור -/
theorem akiva_issur_chal_al_issur_kolel_mosif : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.kolel = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 116a:6] (terutz, kernel=Deontic, app_votes=3/3, stmt_votes=2/3): הוסיף – אין, לא הוסיף – לא -/
theorem kilayim_added_forbids_not_added_does_not : prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.mosif = true ∧ prohibitionTakesEffect LayeringShitta.chachamim Severity.torahSimple Severity.torahSimple LayerMechanism.plain = false := by decide +kernel

/-- [Chullin 116a:12] (machloket, kernel=Deontic, app_votes=3/3, stmt_votes=1/3): רבי יוסי הגלילי סבר חיה דאורייתא, ורבי עקיבא סבר חיה דרבנן -/
theorem chayah_torah_stricter_than_rabbinic : Severity.rank Severity.rabbinic < Severity.rank Severity.torahSimple := by decide +kernel

end Daf_116a

namespace Daf_135b
open Talmud.Semantics.Status

/-- [Chullin 135b:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): דמר סבר יש ברירה, ומר סבר אין ברירה -/
theorem chullin_135b_yesh_vs_ein_bereirah_torah : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.einBereirah LawLevel.torah := by decide +kernel

/-- [Chullin 135b:3] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): ישראל וגוי שלקחו שדה בשותפות -/
theorem chullin_135b_ein_bereirah_rabbinic_only : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Chullin 135b:3] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבן שמעון בן גמליאל אומר: של ישראל חייב, ושל גוי פטור -/
theorem chullin_135b_never_bereirah_strictest : bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_135b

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
