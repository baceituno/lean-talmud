import Talmud.Semantics.Liability
import Talmud.Semantics.Authority
import Talmud.Semantics.Status
import Talmud.Semantics.FamilyStatus
import Talmud.Semantics.TempleAndPurity

/-! Layer 2 consensus-verified halakhic theorems for Tractate Gittin.
    Generated deterministically from 3-pass `claude_sonnet_5_5` formalization (>= 2/3 consensus).
    Verified amudim: 58 | Verified theorems: 166 -/

namespace Talmud.Semantics.Corpus.Gittin

namespace Daf_2b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 2b:1] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): לפי שאין בקיאין לשמה -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 2b:7] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): ואין דבר שבערוה פחות משנים -/
theorem get_without_two_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 2b:2] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): לפי שאין עדים מצויין לקיימו -/
theorem valid_get_requires_lishmah_and_witnesses : ∀ g : GetCase, getValid g = true → g.writtenLishmah = true ∧ g.twoKosherWitnesses = true := by intro g h; cases g with | mk a b c d e => cases a <;> cases e <;> simp_all [getValid]

end Daf_2b

namespace Daf_3a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 3a:11] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): שמע מינה בעינן לשמה -/
theorem get_requires_lishmah : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 3a:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ואין דבר שבערוה פחות משנים -/
theorem get_requires_two_witnesses : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 3a:8] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): בפני נכתב לשמה, בפני נחתם לשמה -/
theorem get_lishmah_distinguishes : getValid ({ writtenLishmah := false, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = false ∧ getValid ({ writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = true := by decide +kernel

end Daf_3a

namespace Daf_3b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 3b:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אין כותבין במחובר לקרקע -/
theorem attached_get_invalid : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, g.detachedFromGround = false → Talmud.Semantics.FamilyStatus.getValid g = false := by intro g h; simp [Talmud.Semantics.FamilyStatus.getValid, h]

/-- [Gittin 3b:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): תלשו, חתמו ונתנו לה -/
theorem detached_then_signed_get_valid : Talmud.Semantics.FamilyStatus.getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ Talmud.Semantics.FamilyStatus.getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := false, deliveredToWifeDomain := true, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 3b:3] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כתב בכתב ידו ואין עליו עדים -/
theorem get_without_witnesses_not_valid : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, g.twoKosherWitnesses = false → Talmud.Semantics.FamilyStatus.getValid g = false := by intro g h; simp [Talmud.Semantics.FamilyStatus.getValid, h]

/-- [Gittin 3b:5] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): וכי לא בעי רבי מאיר כתיבה לשמה -/
theorem get_not_lishmah_not_valid : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, g.writtenLishmah = false → Talmud.Semantics.FamilyStatus.getValid g = false := by intro g h; simp [Talmud.Semantics.FamilyStatus.getValid, h]

end Daf_3b

namespace Daf_4a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 4a:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): עד שתהא כתיבתו וחתימתו בתלוש -/
theorem gittin_4a_detached_required : ∀ g : GetCase, g.detachedFromGround = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 4a:8] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): לפי שאין בקיאין לשמה -/
theorem gittin_4a_lishmah_required : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 4a:2] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): היכא דאיכא עדים -/
theorem gittin_4a_valid_get_has_witnesses : ∀ g : GetCase, getValid g = true → g.twoKosherWitnesses = true := by intro g h; simp_all [getValid]

end Daf_4a

namespace Daf_6b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 6b:6] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): לפי שאין בקיאין לשמה -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 6b:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): שלא תיזקק לעדים -/
theorem get_without_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 6b:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): בפני נכתב ובפני נחתם -/
theorem valid_get_requires_lishmah_and_witnesses : ∀ g : GetCase, getValid g = true → g.writtenLishmah = true ∧ g.twoKosherWitnesses = true := by intro g h; revert h; cases g with | mk a b c d e => cases a <;> cases e <;> simp [getValid]

end Daf_6b

namespace Daf_7b
open Talmud.Semantics.TempleAndPurity

/-- [Gittin 7b:2] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): ופטורה מן המעשר ומן השביעית -/
theorem gittin_7b_east_side_exempt : obligatedInTerumahMaaser { inLandOfIsrael := false, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = false := by decide +kernel

/-- [Gittin 7b:3] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): וחייבת במעשר ובשביעית -/
theorem gittin_7b_west_side_obligated : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true := by decide +kernel

/-- [Gittin 7b:3] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): עד שיודע לך שהיא פטורה -/
theorem gittin_7b_outside_land_never_obligated : ∀ p : ProduceCase, p.inLandOfIsrael = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

end Daf_7b

namespace Daf_9a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 9a:8] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אם יש עליו עדים -/
theorem get_with_all_requirements_valid : getValid ({ writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = true := by decide +kernel

/-- [Gittin 9a:8] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): יתקיים בחותמיו -/
theorem get_without_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 9a:8] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): המביא גט ממדינת הים -/
theorem overseas_get_validity_hinges_on_witnesses : ∀ w : Bool, getValid ({ writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := w } : GetCase) = w := by intro w; cases w <;> rfl

end Daf_9a

namespace Daf_9b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 9b:10] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): והאיכא לשמה -/
theorem gittin_9b_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 9b:12] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): האיכא מחובר -/
theorem gittin_9b_attached_invalid : ∀ g : GetCase, g.detachedFromGround = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 9b:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): עדי מסירה כרתי -/
theorem gittin_9b_no_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_9b

namespace Daf_10a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 10a:5] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): כל גט שיש עליו עד כותי – פסול -/
theorem get_without_kosher_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 10a:5] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): והיו עדיו עדי כותים, והכשיר -/
theorem rabban_gamliel_get_valid_when_witnesses_accepted : getValid ⟨true, true, true, true, true⟩ = true := by decide +kernel

end Daf_10a

namespace Daf_11b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 11b:3] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): גיטין הבאים ממדינת הים ועדים חתומים עליהם -/
theorem gittin_11b_overseas_get_kosher_witnesses_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 11b:1] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): עדים החתומין על הגט ושמותן כשמות גוים -/
theorem gittin_11b_unkosher_witnesses_invalidate_get : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_11b

namespace Daf_19b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 19b:11] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): גט שכתבו עברית ועדיו יונית, יונית ועדיו עברית – כשר -/
theorem get_language_mismatch_still_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 19b:2] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): אם יודעין לקרות ולחתום – חותמין -/
theorem get_without_kosher_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_19b

namespace Daf_20a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 20a:1] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): לשמה, וליכא -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 20a:8] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ואלא משום דכתיב -/
theorem get_not_delivered_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 20a:4] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): והעביר עליו קולמוס לשמה -/
theorem get_retrace_lishmah_distinction : getValid ({ writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = true ∧ getValid ({ writtenLishmah := false, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } : GetCase) = false := by decide +kernel

end Daf_20a

namespace Daf_20b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 20b:7] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך והנייר שלי -/
theorem gittin_20b_paper_mine_not_divorced : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 20b:7] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): על מנת שתחזירי לי את הנייר -/
theorem gittin_20b_return_paper_divorced : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 20b:7] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): הרי זה גיטיך והנייר שלי -/
theorem gittin_20b_no_delivery_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_20b

namespace Daf_21a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 21a:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כתב לה גט ונתנו בחצרו, וכתב לה שטר מתנה עליו – קנאתהו, ומתגרשת בו -/
theorem gittin_21a_courtyard_delivery_get_valid : ∀ b : Bool, getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := b } = b := by decide +kernel

/-- [Gittin 21a:5] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): חצר מהלכת לא קנה -/
theorem gittin_21a_no_acquisition_no_valid_get : ∀ a b c d : Bool, getValid { writtenLishmah := a, husbandWilling := b, detachedFromGround := c, deliveredToWifeDomain := false, twoKosherWitnesses := d } = false := by decide +kernel

/-- [Gittin 21a:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): שאין קיום הגט אלא בחותמיו -/
theorem gittin_21a_get_requires_witness_signatures : ∀ a b c d : Bool, getValid { writtenLishmah := a, husbandWilling := b, detachedFromGround := c, deliveredToWifeDomain := d, twoKosherWitnesses := false } = false := by decide +kernel

end Daf_21a

namespace Daf_21b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 21b:10] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אין כותבין במחובר לקרקע -/
theorem gittin_21b_attached_get_invalid : ∀ g : GetCase, g.detachedFromGround = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 21b:10] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): כתבו במחובר, תלשו וחתמו ונתנו לה – כשר -/
theorem gittin_21b_detached_then_delivered_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 21b:17] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): דשקיל ליה ויהיב ליה ניהלה -/
theorem gittin_21b_undelivered_get_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_21b

namespace Daf_23a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 23a:7] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): כל גט שנכתב שלא לשום אשה – פסול -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 23a:5] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אפילו מצאו באשפה, חתמו, ונתנו לה – כשר -/
theorem meir_found_in_trash_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 23a:9] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): כשהוא חותמו לשמה -/
theorem valid_get_needs_lishmah_and_witnesses : ∀ g : GetCase, getValid g = true → g.writtenLishmah = true ∧ g.twoKosherWitnesses = true := by rintro ⟨a, b, c, d, e⟩ h; simp_all [getValid]

end Daf_23a

namespace Daf_23b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 23b:11] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): בפני נכתב ובפני נחתם -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 23b:6] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): אין העבד נעשה שליח לקבל גט אשה מיד בעלה -/
theorem get_without_delivery_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 23b:11] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): האשה עצמה מביאה את גיטה -/
theorem get_all_conditions_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

end Daf_23b

namespace Daf_24a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 24a:16] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): כל גט שנכתב שלא לשום אשה, פסול -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 24a:7] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): טלי גיטיך מעל גבי קרקע -/
theorem get_not_delivered_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 24a:17] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): כתב לגרש את אשתו ונמלך -/
theorem get_namesake_case_invalid_but_full_valid : getValid ⟨true, true, true, true, true⟩ = true ∧ getValid ⟨false, true, true, true, true⟩ = false := by decide +kernel

end Daf_24a

namespace Daf_24b
open Talmud.Semantics.Status

/-- [Gittin 24b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא קא משמע לן – דאין ברירה -/
theorem gittin_24b_ein_bereirah_torah_fails : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 24b:10] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): כתב לגרש את הגדולה – לא יגרש בו את הקטנה -/
theorem gittin_24b_torah_bereirah_only_yesh : ∀ s : BereirahShitta, bereirahValid s LawLevel.torah = true ↔ s = BereirahShitta.yeshBereirah := by intro s; cases s <;> decide

/-- [Gittin 24b:9] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): וסיפא למה לי -/
theorem gittin_24b_bereirah_dispute_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

end Daf_24b

namespace Daf_25a
open Talmud.Semantics.Status

/-- [Gittin 25a:7] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): אלמא אין ברירה -/
theorem gittin_25a_get_choice_bereirah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah := by decide +kernel

/-- [Gittin 25a:13] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): לא שנא תולה בדעת עצמו ולא שנא תולה בדעת אחרים -/
theorem gittin_25a_rava_uniform_by_shitta : ∀ l : LawLevel, bereirahValid BereirahShitta.yeshBereirah l = true ∧ bereirahValid BereirahShitta.neverBereirah l = false := by intro l; cases l <;> decide

/-- [Gittin 25a:5] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בהא קאמר רבי יוחנן דאין ברירה -/
theorem gittin_25a_ein_bereirah_level_split : bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

end Daf_25a

namespace Daf_25b
open Talmud.Semantics.Status

/-- [Gittin 25b:1] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יהודה ורבי יוסי ורבי שמעון אוסרין -/
theorem gittin_25b_meir_vs_prohibitors : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 25b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): הא רבי שמעון, דתולה בדעת עצמו לית ליה ברירה -/
theorem gittin_25b_shimon_self_dependent : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 25b:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): תולה בדעת אחרים אית ליה ברירה -/
theorem gittin_25b_others_dependent_yesh : bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_25b

namespace Daf_26a
open Talmud.Semantics.Status

/-- [Gittin 26a:2] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): אית להו ברירה -/
theorem yesh_bereirah_works_everywhere : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.yeshBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 26a:3] (kushya, kernel=Status, app_votes=3/3, stmt_votes=3/3): אי אתה מודה שמא יבקע הנוד, ונמצא זה שותה טבלים למפרע -/
theorem ein_bereirah_fails_torah_works_rabbinic : bereirahValid BereirahShitta.einBereirah LawLevel.torah = false ∧ bereirahValid BereirahShitta.einBereirah LawLevel.rabbinic = true := by decide +kernel

/-- [Gittin 26a:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): בין לרבי יהודה בין לרבי שמעון -/
theorem yesh_vs_never_bereirah_differ : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah ≠ bereirahValid BereirahShitta.neverBereirah LawLevel.torah ∧ bereirahValid BereirahShitta.neverBereirah LawLevel.rabbinic = false := by decide +kernel

end Daf_26a

namespace Daf_26b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 26b:13] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): דבעינן כתיבה לשמה -/
theorem get_requires_lishmah : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, g.writtenLishmah = false → Talmud.Semantics.FamilyStatus.getValid g = false := by intro g h; simp [Talmud.Semantics.FamilyStatus.getValid, h]

/-- [Gittin 26b:6] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): עידי מסירה כרתי -/
theorem get_requires_witnesses : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, g.twoKosherWitnesses = false → Talmud.Semantics.FamilyStatus.getValid g = false := by intro g h; simp [Talmud.Semantics.FamilyStatus.getValid, h]

/-- [Gittin 26b:5] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): ורתח עלה וזריק ליה ניהלה -/
theorem valid_get_willing_and_delivered : ∀ g : Talmud.Semantics.FamilyStatus.GetCase, Talmud.Semantics.FamilyStatus.getValid g = true → g.husbandWilling = true ∧ g.deliveredToWifeDomain = true := by intro ⟨a, b, c, d, e⟩ h; cases b <;> cases d <;> simp_all [Talmud.Semantics.FamilyStatus.getValid]

end Daf_26b

namespace Daf_35b
open Talmud.Semantics.Status

/-- [Gittin 35b:3] (terutz, kernel=Status, app_votes=3/3, stmt_votes=2/3): אין הבעל מיפר בקודמין -/
theorem husband_hafarah_not_retroactive : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hatarah 2 1 = false := by decide +kernel

/-- [Gittin 35b:7] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): נדר שהודר ברבים – יש לו הפרה; ואיכא למאן דאמר: אין לו הפרה -/
theorem public_vow_hafarah_dispute : violatesVow CancelMode.hafarah 2 3 = false ∧ violatesVow CancelMode.none 2 3 = true := by decide +kernel

/-- [Gittin 35b:9] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): וחכם מאי דשמע מיפר -/
theorem sage_hatarah_never_violates : ∀ c a : Fin 4, violatesVow CancelMode.hatarah c.val a.val = false := by decide +kernel

end Daf_35b

namespace Daf_36a
open Talmud.Semantics.Authority

/-- [Gittin 36a:13] (kushya, kernel=Authority, app_votes=3/3, stmt_votes=1/3): ומי איכא מידי דמדאורייתא משמטא שביעית, והתקין הלל דלא משמטא -/
theorem gittin_36a_torah_shemitah_no_permanent_repeal : actionLawful RepealReading.rambam ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.raavadTosafot ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.strictEntrenchment ⟨2,2⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false := by decide +kernel

/-- [Gittin 36a:13] (terutz, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אמר אביי: בשביעית בזמן הזה, ורבי היא -/
theorem gittin_36a_abaye_rabbinic_shemitah_bypass : actionLawful RepealReading.rambam ⟨2,2⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = true ∧ actionLawful RepealReading.rambam ⟨1,1⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.permanentRepeal = false ∧ hasLawfulBypass RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.rabbinicTakkanah, ⟨1,1⟩, true, true, true, true⟩ = true := by decide +kernel

/-- [Gittin 36a:11] (mishnah, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הלל התקין פרוסבול -/
theorem gittin_36a_prosbul_monetary_expropriation : actionLawful RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, true⟩ CourtAction.monetaryExpropriation = true ∧ actionLawful RepealReading.strictEntrenchment ⟨1,1⟩ ⟨NormSource.torah, ⟨1,1⟩, true, true, true, false⟩ CourtAction.monetaryExpropriation = false := by decide +kernel

end Daf_36a

namespace Daf_36b
open Talmud.Semantics.Authority

/-- [Gittin 36b:3] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): שב ואל תעשה הוא -/
theorem abaye_shev_veal_taaseh_torah : actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.passiveSuspension = true ∧ actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.permanentRepeal = false := by decide +kernel

/-- [Gittin 36b:3] (memra, kernel=Authority, app_votes=3/3, stmt_votes=1/3): הפקר בית דין – הפקר -/
theorem rava_hefker_beit_din_monetary : actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.monetaryExpropriation = true ∧ actionLawful RepealReading.rambam ⟨1, 1⟩ ({ source := NormSource.torah, enactingCourt := ⟨1, 1⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := false } : HalakhicNorm) CourtAction.monetaryExpropriation = false := by decide +kernel

/-- [Gittin 36b:6] (beraita, kernel=Authority, app_votes=3/3, stmt_votes=1/3): אין בית דין יכול לבטל דברי בית דין חברו, אלא אם כן גדול הימנו בחכמה ובמנין -/
theorem no_repeal_unless_strictly_greater : actionLawful RepealReading.rambam ⟨5, 5⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨6, 5⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = false ∧ actionLawful RepealReading.rambam ⟨6, 6⟩ ({ source := NormSource.rabbinicTakkanah, enactingCourt := ⟨5, 5⟩, spreadToMajority := true, publicCanEndure := true, reasonStillHolds := true, monetaryOnly := true } : HalakhicNorm) CourtAction.permanentRepeal = true := by decide +kernel

end Daf_36b

namespace Daf_42b
open Talmud.Semantics.Liability

/-- [Gittin 42b:4] (kushya, kernel=Liability, app_votes=2/3, stmt_votes=1/3): ושור אינו משלם אלא נזק -/
theorem shor_tam_pays_only_half_damage_muad_full : computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.halfFromBody ∧ computePayment ⟨.keren, .victimDomain, .muad, .animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Gittin 42b:5] (terutz, kernel=Liability, app_votes=2/3, stmt_votes=1/3): כשהכהו אדם -/
theorem adam_pays_full_unlike_keren_tam : computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨.adam, .victimDomain, .tam, .animalOrProduce, false⟩ ≠ computePayment ⟨.keren, .victimDomain, .tam, .animalOrProduce, false⟩ ∧ behaviorallyDistinct .adam .keren = true := by decide +kernel

end Daf_42b

namespace Daf_46b
open Talmud.Semantics.Status

/-- [Gittin 46b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=2/3): בעינן תנאי כפול -/
theorem rMeir_requires_doubled : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; cases t; simp_all [tenaiValid]

/-- [Gittin 46b:13] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בדלא כפליה לתנאיה -/
theorem undoubled_condition_void_act_stands : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true := by decide +kernel

/-- [Gittin 46b:13] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי מאיר, דאמר: בעינן תנאי כפול -/
theorem rMeir_vs_rChanina_undoubled : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

end Daf_46b

namespace Daf_47a
open Talmud.Semantics.TempleAndPurity

/-- [Gittin 47a:11] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הלקט והשכחה והפאה של גוי – חייבין במעשר, אלא אם כן הפקיר -/
theorem gittin_47a_leket_obligated_unless_hefker : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := false, finishedProcessing := true, isShemittahProduce := false } = false := by decide +kernel

/-- [Gittin 47a:12] (kushya, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הא מפקרי וקיימי -/
theorem gittin_47a_hefker_exempts_from_maaser : ∀ p : ProduceCase, p.ownedNotOwnerlessHefker = false → obligatedInTerumahMaaser p = false := by intro p h; simp [obligatedInTerumahMaaser, h]

/-- [Gittin 47a:15] (memra, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): חייבת במעשר, שכבר נתחייבה -/
theorem gittin_47a_obligation_requires_finished_processing : obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := true, isShemittahProduce := false } = true ∧ obligatedInTerumahMaaser { inLandOfIsrael := true, grownFromGround := true, edibleHumanFood := true, ownedNotOwnerlessHefker := true, finishedProcessing := false, isShemittahProduce := false } = false := by decide +kernel

end Daf_47a

namespace Daf_47b
open Talmud.Semantics.Status

/-- [Gittin 47b:1] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=3/3): רבן שמעון בן גמליאל אומר -/
theorem gittin_47b_bereirah_torah_split : bereirahValid BereirahShitta.yeshBereirah LawLevel.torah = true ∧ bereirahValid BereirahShitta.einBereirah LawLevel.torah = false := by decide +kernel

/-- [Gittin 47b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=2/3): עד כאן לא פליגי אלא דמר סבר -/
theorem gittin_47b_ein_bereirah_implies_yesh : ∀ l : LawLevel, bereirahValid BereirahShitta.einBereirah l = true → bereirahValid BereirahShitta.yeshBereirah l = true := by intro l h; rfl

end Daf_47b

namespace Daf_48b
open Talmud.Semantics.Liability

/-- [Gittin 48b:6] (mishnah, kernel=Liability, app_votes=3/3, stmt_votes=1/3): הניזקין שמין להן בעידית -/
theorem nizakin_paid_from_best : computePayment ⟨TortCategory.keren, Domain.victimDomain, WarningStatus.muad, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.esh, Domain.publicDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest := by decide +kernel

/-- [Gittin 48b:12] (kushya, kernel=Liability, app_votes=3/3, stmt_votes=1/3): דאורייתא היא -/
theorem shen_victim_domain_full_from_best_all_cases : allStatuses.all (fun s => allObjects.all (fun o => computePayment ⟨TortCategory.shen, Domain.victimDomain, s, o, false⟩ == Payment.fullFromBest)) = true := by decide +kernel

/-- [Gittin 48b:14] (beraita, kernel=Liability, app_votes=3/3, stmt_votes=1/3): מיטב שדהו ומיטב כרמו ישלם -/
theorem bor_best_payment_except_vessels : computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.animalOrProduce, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.hiddenItem, false⟩ = Payment.fullFromBest ∧ computePayment ⟨TortCategory.bor, Domain.victimDomain, WarningStatus.tam, DamagedObject.vessel, false⟩ = Payment.exempt := by decide +kernel

end Daf_48b

namespace Daf_54b
open Talmud.Semantics.TempleAndPurity

/-- [Gittin 54b:6] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): הכהנים שפגלו במקדש, מזידין – חייבין. -/
theorem gittin_54b_pigul_in_temple_is_pigul_karet : evaluateKorban { korbanClass := KorbanClass.kodashimKalim, location := SlaughterLocation.otherCourtyard, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Gittin 54b:7] (beraita, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=1/3): זבחים שעשיתי עמך, נתפגלו -/
theorem gittin_54b_pigul_intent_outside_temple_only_pasul : evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.outsideTemple, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.invalidPasul ∧ evaluateKorban { korbanClass := KorbanClass.kodsheiKodashim, location := SlaughterLocation.northOfAltar, hasBlemish := false, wrongTimeIntentChutsLizmano := true, wrongPlaceIntentChutsLimkomo := false } = KorbanVerdict.pigulKaret := by decide +kernel

/-- [Gittin 54b:3] (mishnah, kernel=TempleAndPurity, app_votes=3/3, stmt_votes=2/3): נטיעה של ערלה ושל כלאי הכרם שנתערבו -/
theorem gittin_54b_orlah_years_status : treeFruitStatus 3 = TreeFruitStatus.orlahForbiddenBenefit ∧ treeFruitStatus 4 = TreeFruitStatus.netaRevaiRedeemable ∧ treeFruitStatus 5 = TreeFruitStatus.ordinaryPermitted := by decide +kernel

end Daf_54b

namespace Daf_63a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 63a:6] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אינו גט עד שיגיע גט לידה -/
theorem gittin_63a_no_get_before_delivery : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 63a:8] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): משהגיע גט לידה – מגורשת -/
theorem gittin_63a_delivery_completes_get : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 63a:3] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): רצה לחזור – יחזור -/
theorem gittin_63a_retraction_blocks_get : ∀ g : GetCase, g.husbandWilling = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_63a

namespace Daf_64a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 64a:14] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): ואין דבר שבערוה פחות משנים -/
theorem get_needs_two_witnesses : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 64a:9] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): מי קא נפיק גיטא מתותי ידיה -/
theorem get_undelivered_invalid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 64a:8] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): צריכה שתי כיתי עדים -/
theorem get_valid_only_with_witnesses : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := false } = false := by decide +kernel

end Daf_64a

namespace Daf_66a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 66a:11] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הבריא שאמר: ״כתבו גט לאשתי״ – רצה לשחק בה -/
theorem gittin_66a_healthy_joking_not_valid : getValid { writtenLishmah := true, husbandWilling := false, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 66a:12] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אם מעצמו נפל, הרי זה גט -/
theorem gittin_66a_fell_by_himself_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 66a:12] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אם הרוח דחתו – אינו גט -/
theorem gittin_66a_pushed_by_wind_not_valid : ∀ g : GetCase, g.husbandWilling = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_66a

namespace Daf_67b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 67b:9] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): לא אמר כלום -/
theorem cordiacus_unwilling_get_invalid : ∀ g : GetCase, g.husbandWilling = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 67b:10] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי אלו יכתבו ויתנו -/
theorem mute_verified_get_valid_iff_willing : ∀ g : GetCase, g.writtenLishmah = true → g.detachedFromGround = true → g.deliveredToWifeDomain = true → g.twoKosherWitnesses = true → (getValid g = true ↔ g.husbandWilling = true) := by intro g h1 h2 h3 h4; simp [getValid, h1, h2, h3, h4]

/-- [Gittin 67b:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): או כל תרי מינכון -/
theorem get_without_two_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_67b

namespace Daf_71a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 71a:2] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): בודקין אותו שלשה פעמים -/
theorem get_requires_willing_husband : ∀ g : GetCase, g.husbandWilling = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 71a:2] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הרי אלו יכתבו ויתנו -/
theorem get_valid_when_all_conditions_met : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 71a:12] (beraita, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): הוא כותב והן חותמין -/
theorem get_requires_witnesses : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_71a

namespace Daf_71b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 71b:9] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): הרי הגט בטל -/
theorem get_void_without_husband_instruction : ∀ g : GetCase, g.husbandWilling = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 71b:9] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): עד שיאמר לסופר -/
theorem get_validity_iff_husband_instructs : ∀ g : GetCase, g.writtenLishmah = true → g.detachedFromGround = true → g.deliveredToWifeDomain = true → g.twoKosherWitnesses = true → (getValid g = true ↔ g.husbandWilling = true) := by intro g h1 h2 h3 h4; simp [getValid, h1, h2, h3, h4]

end Daf_71b

namespace Daf_72b
open Talmud.Semantics.Status

/-- [Gittin 72b:14] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): רבי יוסי אומר: כזה – גט -/
theorem gittin_72b_yose_vs_meir_tenai_validity : tenaiValid TenaiShitta.rMeir ⟨false, true, true, true, true⟩ = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ = true := by decide +kernel

/-- [Gittin 72b:14] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): כתבוהו בתוך שנים עשר חדש ונתנוהו לאחר שנים עשר חדש -/
theorem gittin_72b_void_condition_vs_valid_condition : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

end Daf_72b

namespace Daf_74a
open Talmud.Semantics.Status

/-- [Gittin 74a:7] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): אם נתנה לו בתוך שלשים יום, מגורשת; ואם לאו, אינה מגורשת -/
theorem gittin_74a_thirty_days_condition_rMeir : conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

/-- [Gittin 74a:6] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטך, על מנת שתתני לי מאתים זוז -/
theorem gittin_74a_valid_condition_both_shittot : (conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false) ∧ (conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false) := by decide +kernel

end Daf_74a

namespace Daf_74b
open Talmud.Semantics.Status

/-- [Gittin 74b:18] (memra, kernel=Status, app_votes=3/3, stmt_votes=3/3): ונתנה לו מדעתו, מגורשת; על כורחו, אינה מגורשת -/
theorem rava_al_menat_given_willingly : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ true = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

/-- [Gittin 74b:2] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): להודיעך כחו דרבי -/
theorem tenai_dispute_undoubled_condition : conditionalActHolds TenaiShitta.rMeir ⟨false, true, true, true, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ⟨false, true, true, true, true⟩ false = false := by decide +kernel

/-- [Gittin 74b:10] (mishnah, kernel=Status, app_votes=3/3, stmt_votes=1/3): יכול להתיר את נדרו שלא על פי חכם -/
theorem hatarah_vs_no_cancel_violation : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.none 2 1 = true ∧ violatesVow CancelMode.hafarah 2 1 = true := by decide +kernel

end Daf_74b

namespace Daf_75a
open Talmud.Semantics.Status

/-- [Gittin 75a:10] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן תנאי כפול -/
theorem gittin_75a_rmeir_requires_doubling : ∀ t : TenaiForm, t.doubled = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Gittin 75a:12] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): תנאי קודם למעשה -/
theorem gittin_75a_rmeir_requires_condition_before_act : ∀ t : TenaiForm, t.condBeforeAct = false → tenaiValid TenaiShitta.rMeir t = false := by intro t h; simp [tenaiValid, h]

/-- [Gittin 75a:10] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא לא כפליה לתנאיה -/
theorem gittin_75a_undoubled_rmeir_vs_rchanina : tenaiValid TenaiShitta.rMeir { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

end Daf_75a

namespace Daf_75b
open Talmud.Semantics.Status

/-- [Gittin 75b:5] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן תנאי קודם למעשה -/
theorem gittin_75b_cond_before_act_required : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Gittin 75b:8] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): בעינן הן קודם ללאו -/
theorem gittin_75b_pos_before_neg_required : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := false, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := false, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

/-- [Gittin 75b:15] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): דמיקל בתנאי -/
theorem gittin_75b_lenient_in_condition_dispute : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_75b

namespace Daf_76a
open Talmud.Semantics.Status

/-- [Gittin 76a:3] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אף על פי שלא נתקיים התנאי, הרי זה גט; לפי שלא אמר לה -/
theorem rMeir_undoubled_condition_void_get_stands : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true := by decide +kernel

/-- [Gittin 76a:4] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתקיים התנאי – הרי זה גט, ואם לאו – אינו גט -/
theorem sages_undoubled_condition_binding : conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) true = true := by decide +kernel

/-- [Gittin 76a:10] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): התם בדלא כפליה לתנאיה, הכא בדכפליה לתנאיה -/
theorem rMeir_resolution_doubled_vs_undoubled : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rMeir (⟨true, true, true, true, true⟩ : TenaiForm) false = false := by decide +kernel

/-- [Gittin 76a:4] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין לך תנאי בכתובים, שאינו כפול -/
theorem rMeir_valid_implies_rChanina_valid : ∀ d p c a n : Bool, tenaiValid TenaiShitta.rMeir (⟨d, p, c, a, n⟩ : TenaiForm) = true → tenaiValid TenaiShitta.rChaninaBenGamliel (⟨d, p, c, a, n⟩ : TenaiForm) = true := by decide +kernel

end Daf_76a

namespace Daf_76b
open Talmud.Semantics.Status

/-- [Gittin 76b:4] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): הגיע לעכו וחזר -/
theorem abaye_doubled_condition_unmet : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) = true ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

/-- [Gittin 76b:2] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): תרי תנאי קאמר לה -/
theorem abaye_two_conditions_vs_single : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = false ∧ conditionalActHolds TenaiShitta.rMeir ({ doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } : TenaiForm) false = true := by decide +kernel

/-- [Gittin 76b:15] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): רבי יוסי אומר: כזה – גט -/
theorem act_before_condition_dispute : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) = true := by decide +kernel

end Daf_76b

namespace Daf_77b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 77b:6] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ולא הספיק למיתביה לה -/
theorem undelivered_get_invalid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 77b:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): גיטה וחצרה באין כאחד -/
theorem get_requires_domain_delivery : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 77b:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): לא שנא ארוסה ולא שנא נשואה -/
theorem get_valid_when_delivered_to_domain : ∀ g : GetCase, g.writtenLishmah = true → g.husbandWilling = true → g.detachedFromGround = true → g.deliveredToWifeDomain = true → g.twoKosherWitnesses = true → getValid g = true := by intro g h1 h2 h3 h4 h5; simp [getValid, h1, h2, h3, h4, h5]

end Daf_77b

namespace Daf_78a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 78a:24] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): קרוב לה – מגורשת. קרוב לו – אינה מגורשת -/
theorem gittin_78a_near_her_vs_near_him : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 78a:13] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אינו גט, עד שיאמר לה -/
theorem gittin_78a_no_willing_giving_invalid : getValid { writtenLishmah := true, husbandWilling := false, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 78a:9] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): מקום חיקה קנוי לה, מקום קלתה קנוי לה -/
theorem gittin_78a_valid_get_requires_her_domain : ∀ g : GetCase, getValid g = true → g.deliveredToWifeDomain = true := by intro ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Daf_78a

namespace Daf_78b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 78b:15] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אם יכול לנתקו ולהביאו אצלו -/
theorem get_not_delivered_not_valid : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 78b:15] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): גט בידה ומשיחה בידו -/
theorem get_delivered_all_conditions_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 78b:16] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): בעינן כריתות -/
theorem valid_get_requires_delivery : ∀ g : GetCase, getValid g = true → g.deliveredToWifeDomain = true := by intro g h; cases hd : g.deliveredToWifeDomain <;> simp_all [getValid]

end Daf_78b

namespace Daf_79a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 79a:1] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): כיון שהגיע לאויר הגג – הרי זו מגורשת -/
theorem gittin_79a_reach_domain_divorces : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true ∧ getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 79a:21] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): אבל הכא משום אינטורי הוא, והא לא מינטר -/
theorem gittin_79a_no_delivery_no_get : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 79a:20] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אבל הכא משום אינטורי הוא, והא מינטר -/
theorem gittin_79a_valid_iff_all_conditions : ∀ g : GetCase, getValid g = true ↔ (g.writtenLishmah = true ∧ g.husbandWilling = true ∧ g.detachedFromGround = true ∧ g.deliveredToWifeDomain = true ∧ g.twoKosherWitnesses = true) := by intro g; cases g <;> simp [getValid, and_assoc]

end Daf_79a

namespace Daf_79b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 79b:3] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): כיון שהגיע לאויר מחיצות החיצונה -/
theorem gittin_79b_courtyard_thrown_get_valid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := true, twoKosherWitnesses := true } = true := by decide +kernel

/-- [Gittin 79b:5] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): אפילו הגיע לאויר פנימית -/
theorem gittin_79b_kupah_thrown_get_invalid : getValid { writtenLishmah := true, husbandWilling := true, detachedFromGround := true, deliveredToWifeDomain := false, twoKosherWitnesses := true } = false := by decide +kernel

/-- [Gittin 79b:6] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): דהא לא נח -/
theorem gittin_79b_no_delivery_no_valid_get : ∀ g : GetCase, g.deliveredToWifeDomain = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_79b

namespace Daf_82a
open Talmud.Semantics.Status

/-- [Gittin 82a:9] (memra, kernel=Status, app_votes=2/3, stmt_votes=1/3): מידי דהוה אכל תנאי דעלמא -/
theorem gittin_82a_ordinary_condition_follows_condMet : ∀ c : Bool, conditionalActHolds TenaiShitta.rMeir { doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } c = c := by decide +kernel

/-- [Gittin 82a:13] (machloket, kernel=Status, app_votes=2/3, stmt_votes=1/3): על מנת שלא תנשאי לפלוני -/
theorem gittin_82a_al_menat_condition_shitta_split : conditionalActHolds TenaiShitta.rMeir { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel { doubled := false, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := true } false = false := by decide +kernel

end Daf_82a

namespace Daf_83b
open Talmud.Semantics.Status

/-- [Gittin 83b:13] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): אין חכם מתיר כלום אלא בחרטה -/
theorem gittin_83b_hatarah_retroactive : violatesVow CancelMode.hatarah 2 1 = false ∧ violatesVow CancelMode.none 2 1 = true := by decide +kernel

/-- [Gittin 83b:14] (terutz, kernel=Status, app_votes=3/3, stmt_votes=1/3): אשה נודרת ובעל מיפר -/
theorem gittin_83b_hafarah_prospective : violatesVow CancelMode.hafarah 2 1 = true ∧ violatesVow CancelMode.hafarah 2 3 = false := by decide +kernel

/-- [Gittin 83b:16] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): הרי זה גיטיך על מנת שלא תשתי יין -/
theorem gittin_83b_conditional_get_shitta_split : conditionalActHolds TenaiShitta.rMeir (⟨false, true, true, true, true⟩ : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel (⟨false, true, true, true, true⟩ : TenaiForm) false = false := by decide +kernel

end Daf_83b

namespace Daf_84a
open Talmud.Semantics.Status

/-- [Gittin 84a:14] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): אינו אלא כמפליגה בדברים, וכשר -/
theorem impossible_condition_get_stands : ∀ (s : TenaiShitta) (t : TenaiForm) (c : Bool), t.achievable = false → conditionalActHolds s t c = true := by intro s t c h; simp [conditionalActHolds, tenaiValid, h]

/-- [Gittin 84a:15] (memra, kernel=Status, app_votes=3/3, stmt_votes=1/3): הא אי אפשר – תנאו בטל -/
theorem impossible_condition_invalid : ∀ (s : TenaiShitta) (t : TenaiForm), t.achievable = false → tenaiValid s t = false := by intro s t h; simp [tenaiValid, h]

/-- [Gittin 84a:16] (machloket, kernel=Status, app_votes=3/3, stmt_votes=1/3): אמר אביי: היא היא. רבא אמר: אפשר דאכלה ולקיא -/
theorem achievable_vs_impossible_unmet_condition : conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, false, true⟩ false = true ∧ conditionalActHolds TenaiShitta.rMeir ⟨true, true, true, true, true⟩ false = false := by decide +kernel

end Daf_84a

namespace Daf_84b
open Talmud.Semantics.Status

/-- [Gittin 84b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=1/3): וכל המתנה על מה שכתוב בתורה – תנאו בטל -/
theorem gittin_84b_against_torah_invalid : tenaiValid TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false ∧ tenaiValid TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) = false := by decide +kernel

/-- [Gittin 84b:4] (kushya, kernel=Status, app_votes=3/3, stmt_votes=2/3): ותיפוק ליה דמתנה על מה שכתוב בתורה הוא -/
theorem gittin_84b_void_condition_act_stands : conditionalActHolds TenaiShitta.rMeir ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) false = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := true, posBeforeNeg := true, condBeforeAct := true, achievable := true, notAgainstTorah := false } : TenaiForm) false = true := by decide +kernel

/-- [Gittin 84b:2] (beraita, kernel=Status, app_votes=3/3, stmt_votes=1/3): נתקיים התנאי – הרי זה גט; ואם לאו – אינו גט -/
theorem gittin_84b_valid_condition_decides : conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) true = true ∧ conditionalActHolds TenaiShitta.rChaninaBenGamliel ({ doubled := false, posBeforeNeg := false, condBeforeAct := false, achievable := true, notAgainstTorah := true } : TenaiForm) false = false := by decide +kernel

end Daf_84b

namespace Daf_86a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 86a:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): יש בו זמן, ואין בו אלא עד אחד -/
theorem gittin_86a_one_witness_invalid : getValid ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- [Gittin 86a:5] (mishnah, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): הרי אלו שלשה גיטין פסולין -/
theorem gittin_86a_valid_requires_witnesses : ∀ a b c d e : Bool, getValid ⟨a, b, c, d, e⟩ = true → e = true := by decide +kernel

/-- [Gittin 86a:6] (machloket, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): אף על פי שאין עליו עדים, אלא שנתנו לה בפני עדים – כשר -/
theorem gittin_86a_eliezer_delivery_before_witnesses : getValid ⟨true, true, true, true, true⟩ = true := by decide +kernel

end Daf_86a

namespace Daf_86b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 86b:33] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): דבעי רבי אלעזר כתיבה לשמה -/
theorem get_not_lishmah_invalid : ∀ g : GetCase, g.writtenLishmah = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 86b:10] (beraita, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): כתב בכתב ידו ואין עליו עדים -/
theorem get_without_witnesses_invalid : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

/-- [Gittin 86b:11] (kushya, kernel=FamilyStatus, app_votes=3/3, stmt_votes=3/3): צרתה אתיא ליבומי -/
theorem cowife_comes_to_yibbum : evaluateYibbum { husbandDiedChildless := true, hasPaternalBrother := true, brotherWasAliveBeforeDeath := true, wifeIsErvahToBrother := false } = YibbumVerdict.yibbumOrChalitzahRequired := by decide +kernel

end Daf_86b

namespace Daf_87b
open Talmud.Semantics.FamilyStatus

/-- [Gittin 87b:11] (mishnah, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): גט שכתבו עברית ועדיו יוונית -/
theorem gittin_87b_hebrew_get_greek_witnesses_valid : getValid ⟨true, true, true, true, true⟩ = true := by decide +kernel

/-- [Gittin 87b:6] (kushya, kernel=FamilyStatus, app_votes=2/3, stmt_votes=1/3): דלמא גונדלית חתים -/
theorem gittin_87b_gundalit_not_two_witnesses_invalid : getValid ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- [Gittin 87b:8] (memra, kernel=FamilyStatus, app_votes=2/3, stmt_votes=2/3): ותלתא אחד, וחד אחד -/
theorem gittin_87b_no_two_kosher_witnesses_invalidates : ∀ g : GetCase, g.twoKosherWitnesses = false → getValid g = false := by intro g h; simp [getValid, h]

end Daf_87b

namespace Daf_89a
open Talmud.Semantics.FamilyStatus

/-- [Gittin 89a:19] (terutz, kernel=FamilyStatus, app_votes=3/3, stmt_votes=2/3): ולא הוה בהו שוה פרוטה -/
theorem gittin_89a_no_perutah_void : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

/-- [Gittin 89a:19] (memra, kernel=FamilyStatus, app_votes=3/3, stmt_votes=1/3): עיינו בהו רבנן בקידושי -/
theorem gittin_89a_perutah_threshold : evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 1, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.validPermitted ∧ evaluateKiddushin KiddushinShitta.beitHillel { mode := KiddushinMode.kesef, valuePerutot := 0, twoKosherWitnesses := true, womanConsents := true, barrier := RelationBarrier.none } = KiddushinOutcome.void := by decide +kernel

end Daf_89a

end Talmud.Semantics.Corpus.Gittin
