import Talmud.Kernel.Structure

/-!
# Canonical Mishnah index (all 63 tractates, chapter and mishnah counts)

Generated deterministically from Sefaria's canonical Mishnah shape table.
-/

namespace Talmud.Index.Mishnah

def chaptersOf : MishnahTractate → List Nat
  | .berakhot => [5, 8, 6, 7, 5, 8, 5, 8, 5]
  | .peah => [6, 8, 8, 11, 8, 11, 8, 9]
  | .demai => [4, 5, 6, 7, 11, 12, 8]
  | .kilayim => [9, 11, 7, 9, 8, 9, 8, 6, 10]
  | .sheviit => [8, 10, 10, 10, 9, 6, 7, 11, 9, 9]
  | .terumot => [10, 6, 9, 13, 9, 6, 7, 12, 7, 12, 10]
  | .maasrot => [8, 8, 10, 6, 8]
  | .maaserSheni => [7, 10, 13, 12, 15]
  | .challah => [9, 8, 10, 11]
  | .orlah => [9, 17, 9]
  | .bikkurim => [11, 11, 12, 5]
  | .shabbat => [11, 7, 6, 2, 4, 10, 4, 7, 7, 6, 6, 6, 7, 4, 3, 8, 8, 3, 6, 5, 3, 6, 5, 5]
  | .eruvin => [10, 6, 9, 11, 9, 10, 11, 11, 4, 15]
  | .pesachim => [7, 8, 8, 9, 10, 6, 13, 8, 11, 9]
  | .shekalim => [7, 5, 4, 9, 6, 6, 7, 8]
  | .yoma => [8, 7, 11, 6, 7, 8, 5, 9]
  | .sukkah => [11, 9, 15, 10, 8]
  | .beitzah => [10, 10, 8, 7, 7]
  | .roshHashanah => [9, 9, 8, 9]
  | .taanit => [7, 10, 9, 8]
  | .megillah => [11, 6, 6, 10]
  | .moedKatan => [10, 5, 9]
  | .chagigah => [8, 7, 8]
  | .yevamot => [4, 10, 10, 13, 6, 6, 6, 6, 6, 9, 7, 6, 13, 9, 10, 7]
  | .ketubot => [10, 10, 9, 12, 9, 7, 10, 8, 9, 6, 6, 4, 11]
  | .nedarim => [4, 5, 11, 8, 6, 10, 9, 7, 10, 8, 12]
  | .nazir => [7, 10, 7, 7, 7, 11, 4, 2, 5]
  | .sotah => [9, 6, 8, 5, 5, 4, 8, 7, 15]
  | .gittin => [6, 7, 8, 9, 9, 7, 9, 10, 10]
  | .kiddushin => [10, 10, 13, 14]
  | .bavaKamma => [4, 6, 11, 9, 7, 6, 7, 7, 12, 10]
  | .bavaMetzia => [8, 11, 12, 12, 11, 8, 11, 9, 13, 6]
  | .bavaBatra => [6, 14, 8, 9, 11, 8, 4, 8, 10, 8]
  | .sanhedrin => [6, 5, 8, 5, 5, 6, 11, 7, 6, 6, 6]
  | .makkot => [10, 8, 16]
  | .shevuot => [7, 5, 11, 13, 5, 7, 8, 6]
  | .eduyot => [14, 10, 12, 12, 7, 3, 9, 7]
  | .avodahZarah => [9, 7, 10, 12, 12]
  | .avot => [18, 16, 18, 22, 23, 11]
  | .horayot => [5, 7, 8]
  | .zevachim => [4, 5, 6, 6, 8, 7, 6, 12, 7, 8, 8, 6, 8, 10]
  | .menachot => [4, 5, 7, 5, 9, 7, 6, 7, 9, 9, 9, 5, 11]
  | .chullin => [7, 10, 7, 7, 5, 7, 6, 6, 8, 4, 2, 5]
  | .bekhorot => [7, 9, 4, 10, 6, 12, 7, 10, 8]
  | .arakhin => [4, 6, 5, 4, 6, 5, 5, 7, 8]
  | .temurah => [6, 3, 5, 4, 6, 5, 6]
  | .keritot => [7, 6, 10, 3, 8, 9]
  | .meilah => [4, 9, 8, 6, 5, 6]
  | .tamid => [4, 5, 9, 3, 6, 3, 4]
  | .middot => [9, 6, 8, 7, 4]
  | .kinnim => [4, 5, 6]
  | .kelim => [9, 8, 8, 4, 11, 4, 6, 11, 8, 8, 9, 8, 8, 8, 6, 8, 17, 9, 10, 7, 3, 10, 5, 17, 9, 9, 12, 10, 8, 4]
  | .oholot => [8, 7, 7, 3, 7, 7, 6, 6, 16, 7, 9, 8, 6, 7, 10, 5, 5, 10]
  | .negaim => [6, 5, 8, 11, 5, 8, 5, 10, 3, 10, 12, 7, 12, 13]
  | .parah => [4, 5, 11, 4, 9, 5, 12, 11, 9, 6, 9, 11]
  | .tahorot => [9, 8, 8, 13, 9, 10, 9, 9, 9, 8]
  | .mikvaot => [8, 10, 4, 5, 6, 11, 7, 5, 7, 8]
  | .niddah => [7, 7, 7, 7, 9, 14, 5, 4, 11, 8]
  | .makhshirin => [6, 11, 8, 10, 11, 8]
  | .zavim => [6, 4, 3, 7, 12]
  | .tevulYom => [5, 8, 6, 7]
  | .yadayim => [5, 4, 5, 8]
  | .oktzin => [6, 10, 12]

def treeOf : MishnahTractate → NatTree
  | .berakhot => (.node 4 5 (.node 2 6 (.node 1 8 (.node 0 5 .leaf .leaf) .leaf) (.node 3 7 .leaf .leaf)) (.node 7 8 (.node 6 5 (.node 5 8 .leaf .leaf) .leaf) (.node 8 5 .leaf .leaf)))
  | .peah => (.node 4 8 (.node 2 8 (.node 1 8 (.node 0 6 .leaf .leaf) .leaf) (.node 3 11 .leaf .leaf)) (.node 6 8 (.node 5 11 .leaf .leaf) (.node 7 9 .leaf .leaf)))
  | .demai => (.node 3 7 (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 6 .leaf .leaf)) (.node 5 12 (.node 4 11 .leaf .leaf) (.node 6 8 .leaf .leaf)))
  | .kilayim => (.node 4 8 (.node 2 7 (.node 1 11 (.node 0 9 .leaf .leaf) .leaf) (.node 3 9 .leaf .leaf)) (.node 7 6 (.node 6 8 (.node 5 9 .leaf .leaf) .leaf) (.node 8 10 .leaf .leaf)))
  | .sheviit => (.node 5 6 (.node 2 10 (.node 1 10 (.node 0 8 .leaf .leaf) .leaf) (.node 4 9 (.node 3 10 .leaf .leaf) .leaf)) (.node 8 9 (.node 7 11 (.node 6 7 .leaf .leaf) .leaf) (.node 9 9 .leaf .leaf)))
  | .terumot => (.node 5 6 (.node 2 9 (.node 1 6 (.node 0 10 .leaf .leaf) .leaf) (.node 4 9 (.node 3 13 .leaf .leaf) .leaf)) (.node 8 7 (.node 7 12 (.node 6 7 .leaf .leaf) .leaf) (.node 10 10 (.node 9 12 .leaf .leaf) .leaf)))
  | .maasrot => (.node 2 10 (.node 1 8 (.node 0 8 .leaf .leaf) .leaf) (.node 4 8 (.node 3 6 .leaf .leaf) .leaf))
  | .maaserSheni => (.node 2 13 (.node 1 10 (.node 0 7 .leaf .leaf) .leaf) (.node 4 15 (.node 3 12 .leaf .leaf) .leaf))
  | .challah => (.node 2 10 (.node 1 8 (.node 0 9 .leaf .leaf) .leaf) (.node 3 11 .leaf .leaf))
  | .orlah => (.node 1 17 (.node 0 9 .leaf .leaf) (.node 2 9 .leaf .leaf))
  | .bikkurim => (.node 2 12 (.node 1 11 (.node 0 11 .leaf .leaf) .leaf) (.node 3 5 .leaf .leaf))
  | .shabbat => (.node 12 7 (.node 6 4 (.node 3 2 (.node 1 7 (.node 0 11 .leaf .leaf) (.node 2 6 .leaf .leaf)) (.node 5 10 (.node 4 4 .leaf .leaf) .leaf)) (.node 9 6 (.node 8 7 (.node 7 7 .leaf .leaf) .leaf) (.node 11 6 (.node 10 6 .leaf .leaf) .leaf))) (.node 18 6 (.node 15 8 (.node 14 3 (.node 13 4 .leaf .leaf) .leaf) (.node 17 3 (.node 16 8 .leaf .leaf) .leaf)) (.node 21 6 (.node 20 3 (.node 19 5 .leaf .leaf) .leaf) (.node 23 5 (.node 22 5 .leaf .leaf) .leaf))))
  | .eruvin => (.node 5 10 (.node 2 9 (.node 1 6 (.node 0 10 .leaf .leaf) .leaf) (.node 4 9 (.node 3 11 .leaf .leaf) .leaf)) (.node 8 4 (.node 7 11 (.node 6 11 .leaf .leaf) .leaf) (.node 9 15 .leaf .leaf)))
  | .pesachim => (.node 5 6 (.node 2 8 (.node 1 8 (.node 0 7 .leaf .leaf) .leaf) (.node 4 10 (.node 3 9 .leaf .leaf) .leaf)) (.node 8 11 (.node 7 8 (.node 6 13 .leaf .leaf) .leaf) (.node 9 9 .leaf .leaf)))
  | .shekalim => (.node 4 6 (.node 2 4 (.node 1 5 (.node 0 7 .leaf .leaf) .leaf) (.node 3 9 .leaf .leaf)) (.node 6 7 (.node 5 6 .leaf .leaf) (.node 7 8 .leaf .leaf)))
  | .yoma => (.node 4 7 (.node 2 11 (.node 1 7 (.node 0 8 .leaf .leaf) .leaf) (.node 3 6 .leaf .leaf)) (.node 6 5 (.node 5 8 .leaf .leaf) (.node 7 9 .leaf .leaf)))
  | .sukkah => (.node 2 15 (.node 1 9 (.node 0 11 .leaf .leaf) .leaf) (.node 4 8 (.node 3 10 .leaf .leaf) .leaf))
  | .beitzah => (.node 2 8 (.node 1 10 (.node 0 10 .leaf .leaf) .leaf) (.node 4 7 (.node 3 7 .leaf .leaf) .leaf))
  | .roshHashanah => (.node 2 8 (.node 1 9 (.node 0 9 .leaf .leaf) .leaf) (.node 3 9 .leaf .leaf))
  | .taanit => (.node 2 9 (.node 1 10 (.node 0 7 .leaf .leaf) .leaf) (.node 3 8 .leaf .leaf))
  | .megillah => (.node 2 6 (.node 1 6 (.node 0 11 .leaf .leaf) .leaf) (.node 3 10 .leaf .leaf))
  | .moedKatan => (.node 1 5 (.node 0 10 .leaf .leaf) (.node 2 9 .leaf .leaf))
  | .chagigah => (.node 1 7 (.node 0 8 .leaf .leaf) (.node 2 8 .leaf .leaf))
  | .yevamot => (.node 8 6 (.node 4 6 (.node 2 10 (.node 1 10 (.node 0 4 .leaf .leaf) .leaf) (.node 3 13 .leaf .leaf)) (.node 6 6 (.node 5 6 .leaf .leaf) (.node 7 6 .leaf .leaf))) (.node 12 13 (.node 10 7 (.node 9 9 .leaf .leaf) (.node 11 6 .leaf .leaf)) (.node 14 10 (.node 13 9 .leaf .leaf) (.node 15 7 .leaf .leaf))))
  | .ketubot => (.node 6 10 (.node 3 12 (.node 1 10 (.node 0 10 .leaf .leaf) (.node 2 9 .leaf .leaf)) (.node 5 7 (.node 4 9 .leaf .leaf) .leaf)) (.node 10 6 (.node 8 9 (.node 7 8 .leaf .leaf) (.node 9 6 .leaf .leaf)) (.node 12 11 (.node 11 4 .leaf .leaf) .leaf)))
  | .nedarim => (.node 5 10 (.node 2 11 (.node 1 5 (.node 0 4 .leaf .leaf) .leaf) (.node 4 6 (.node 3 8 .leaf .leaf) .leaf)) (.node 8 10 (.node 7 7 (.node 6 9 .leaf .leaf) .leaf) (.node 10 12 (.node 9 8 .leaf .leaf) .leaf)))
  | .nazir => (.node 4 7 (.node 2 7 (.node 1 10 (.node 0 7 .leaf .leaf) .leaf) (.node 3 7 .leaf .leaf)) (.node 7 2 (.node 6 4 (.node 5 11 .leaf .leaf) .leaf) (.node 8 5 .leaf .leaf)))
  | .sotah => (.node 4 5 (.node 2 8 (.node 1 6 (.node 0 9 .leaf .leaf) .leaf) (.node 3 5 .leaf .leaf)) (.node 7 7 (.node 6 8 (.node 5 4 .leaf .leaf) .leaf) (.node 8 15 .leaf .leaf)))
  | .gittin => (.node 4 9 (.node 2 8 (.node 1 7 (.node 0 6 .leaf .leaf) .leaf) (.node 3 9 .leaf .leaf)) (.node 7 10 (.node 6 9 (.node 5 7 .leaf .leaf) .leaf) (.node 8 10 .leaf .leaf)))
  | .kiddushin => (.node 2 13 (.node 1 10 (.node 0 10 .leaf .leaf) .leaf) (.node 3 14 .leaf .leaf))
  | .bavaKamma => (.node 5 6 (.node 2 11 (.node 1 6 (.node 0 4 .leaf .leaf) .leaf) (.node 4 7 (.node 3 9 .leaf .leaf) .leaf)) (.node 8 12 (.node 7 7 (.node 6 7 .leaf .leaf) .leaf) (.node 9 10 .leaf .leaf)))
  | .bavaMetzia => (.node 5 8 (.node 2 12 (.node 1 11 (.node 0 8 .leaf .leaf) .leaf) (.node 4 11 (.node 3 12 .leaf .leaf) .leaf)) (.node 8 13 (.node 7 9 (.node 6 11 .leaf .leaf) .leaf) (.node 9 6 .leaf .leaf)))
  | .bavaBatra => (.node 5 8 (.node 2 8 (.node 1 14 (.node 0 6 .leaf .leaf) .leaf) (.node 4 11 (.node 3 9 .leaf .leaf) .leaf)) (.node 8 10 (.node 7 8 (.node 6 4 .leaf .leaf) .leaf) (.node 9 8 .leaf .leaf)))
  | .sanhedrin => (.node 5 6 (.node 2 8 (.node 1 5 (.node 0 6 .leaf .leaf) .leaf) (.node 4 5 (.node 3 5 .leaf .leaf) .leaf)) (.node 8 6 (.node 7 7 (.node 6 11 .leaf .leaf) .leaf) (.node 10 6 (.node 9 6 .leaf .leaf) .leaf)))
  | .makkot => (.node 1 8 (.node 0 10 .leaf .leaf) (.node 2 16 .leaf .leaf))
  | .shevuot => (.node 4 5 (.node 2 11 (.node 1 5 (.node 0 7 .leaf .leaf) .leaf) (.node 3 13 .leaf .leaf)) (.node 6 8 (.node 5 7 .leaf .leaf) (.node 7 6 .leaf .leaf)))
  | .eduyot => (.node 4 7 (.node 2 12 (.node 1 10 (.node 0 14 .leaf .leaf) .leaf) (.node 3 12 .leaf .leaf)) (.node 6 9 (.node 5 3 .leaf .leaf) (.node 7 7 .leaf .leaf)))
  | .avodahZarah => (.node 2 10 (.node 1 7 (.node 0 9 .leaf .leaf) .leaf) (.node 4 12 (.node 3 12 .leaf .leaf) .leaf))
  | .avot => (.node 3 22 (.node 1 16 (.node 0 18 .leaf .leaf) (.node 2 18 .leaf .leaf)) (.node 5 11 (.node 4 23 .leaf .leaf) .leaf))
  | .horayot => (.node 1 7 (.node 0 5 .leaf .leaf) (.node 2 8 .leaf .leaf))
  | .zevachim => (.node 7 12 (.node 3 6 (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 6 .leaf .leaf)) (.node 5 7 (.node 4 8 .leaf .leaf) (.node 6 6 .leaf .leaf))) (.node 11 6 (.node 9 8 (.node 8 7 .leaf .leaf) (.node 10 8 .leaf .leaf)) (.node 13 10 (.node 12 8 .leaf .leaf) .leaf)))
  | .menachot => (.node 6 6 (.node 3 5 (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 7 .leaf .leaf)) (.node 5 7 (.node 4 9 .leaf .leaf) .leaf)) (.node 10 9 (.node 8 9 (.node 7 7 .leaf .leaf) (.node 9 9 .leaf .leaf)) (.node 12 11 (.node 11 5 .leaf .leaf) .leaf)))
  | .chullin => (.node 6 6 (.node 3 7 (.node 1 10 (.node 0 7 .leaf .leaf) (.node 2 7 .leaf .leaf)) (.node 5 7 (.node 4 5 .leaf .leaf) .leaf)) (.node 9 4 (.node 8 8 (.node 7 6 .leaf .leaf) .leaf) (.node 11 5 (.node 10 2 .leaf .leaf) .leaf)))
  | .bekhorot => (.node 4 6 (.node 2 4 (.node 1 9 (.node 0 7 .leaf .leaf) .leaf) (.node 3 10 .leaf .leaf)) (.node 7 10 (.node 6 7 (.node 5 12 .leaf .leaf) .leaf) (.node 8 8 .leaf .leaf)))
  | .arakhin => (.node 4 6 (.node 2 5 (.node 1 6 (.node 0 4 .leaf .leaf) .leaf) (.node 3 4 .leaf .leaf)) (.node 7 7 (.node 6 5 (.node 5 5 .leaf .leaf) .leaf) (.node 8 8 .leaf .leaf)))
  | .temurah => (.node 3 4 (.node 1 3 (.node 0 6 .leaf .leaf) (.node 2 5 .leaf .leaf)) (.node 5 5 (.node 4 6 .leaf .leaf) (.node 6 6 .leaf .leaf)))
  | .keritot => (.node 3 3 (.node 1 6 (.node 0 7 .leaf .leaf) (.node 2 10 .leaf .leaf)) (.node 5 9 (.node 4 8 .leaf .leaf) .leaf))
  | .meilah => (.node 3 6 (.node 1 9 (.node 0 4 .leaf .leaf) (.node 2 8 .leaf .leaf)) (.node 5 6 (.node 4 5 .leaf .leaf) .leaf))
  | .tamid => (.node 3 3 (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 9 .leaf .leaf)) (.node 5 3 (.node 4 6 .leaf .leaf) (.node 6 4 .leaf .leaf)))
  | .middot => (.node 2 8 (.node 1 6 (.node 0 9 .leaf .leaf) .leaf) (.node 4 4 (.node 3 7 .leaf .leaf) .leaf))
  | .kinnim => (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 6 .leaf .leaf))
  | .kelim => (.node 15 8 (.node 7 11 (.node 3 4 (.node 1 8 (.node 0 9 .leaf .leaf) (.node 2 8 .leaf .leaf)) (.node 5 4 (.node 4 11 .leaf .leaf) (.node 6 6 .leaf .leaf))) (.node 11 8 (.node 9 8 (.node 8 8 .leaf .leaf) (.node 10 9 .leaf .leaf)) (.node 13 8 (.node 12 8 .leaf .leaf) (.node 14 6 .leaf .leaf)))) (.node 23 17 (.node 19 7 (.node 17 9 (.node 16 17 .leaf .leaf) (.node 18 10 .leaf .leaf)) (.node 21 10 (.node 20 3 .leaf .leaf) (.node 22 5 .leaf .leaf))) (.node 27 10 (.node 25 9 (.node 24 9 .leaf .leaf) (.node 26 12 .leaf .leaf)) (.node 29 4 (.node 28 8 .leaf .leaf) .leaf))))
  | .oholot => (.node 9 7 (.node 4 7 (.node 2 7 (.node 1 7 (.node 0 8 .leaf .leaf) .leaf) (.node 3 3 .leaf .leaf)) (.node 7 6 (.node 6 6 (.node 5 7 .leaf .leaf) .leaf) (.node 8 16 .leaf .leaf))) (.node 14 10 (.node 12 6 (.node 11 8 (.node 10 9 .leaf .leaf) .leaf) (.node 13 7 .leaf .leaf)) (.node 16 5 (.node 15 5 .leaf .leaf) (.node 17 10 .leaf .leaf))))
  | .negaim => (.node 7 10 (.node 3 11 (.node 1 5 (.node 0 6 .leaf .leaf) (.node 2 8 .leaf .leaf)) (.node 5 8 (.node 4 5 .leaf .leaf) (.node 6 5 .leaf .leaf))) (.node 11 7 (.node 9 10 (.node 8 3 .leaf .leaf) (.node 10 12 .leaf .leaf)) (.node 13 13 (.node 12 12 .leaf .leaf) .leaf)))
  | .parah => (.node 6 12 (.node 3 4 (.node 1 5 (.node 0 4 .leaf .leaf) (.node 2 11 .leaf .leaf)) (.node 5 5 (.node 4 9 .leaf .leaf) .leaf)) (.node 9 6 (.node 8 9 (.node 7 11 .leaf .leaf) .leaf) (.node 11 11 (.node 10 9 .leaf .leaf) .leaf)))
  | .tahorot => (.node 5 10 (.node 2 8 (.node 1 8 (.node 0 9 .leaf .leaf) .leaf) (.node 4 9 (.node 3 13 .leaf .leaf) .leaf)) (.node 8 9 (.node 7 9 (.node 6 9 .leaf .leaf) .leaf) (.node 9 8 .leaf .leaf)))
  | .mikvaot => (.node 5 11 (.node 2 4 (.node 1 10 (.node 0 8 .leaf .leaf) .leaf) (.node 4 6 (.node 3 5 .leaf .leaf) .leaf)) (.node 8 7 (.node 7 5 (.node 6 7 .leaf .leaf) .leaf) (.node 9 8 .leaf .leaf)))
  | .niddah => (.node 5 14 (.node 2 7 (.node 1 7 (.node 0 7 .leaf .leaf) .leaf) (.node 4 9 (.node 3 7 .leaf .leaf) .leaf)) (.node 8 11 (.node 7 4 (.node 6 5 .leaf .leaf) .leaf) (.node 9 8 .leaf .leaf)))
  | .makhshirin => (.node 3 10 (.node 1 11 (.node 0 6 .leaf .leaf) (.node 2 8 .leaf .leaf)) (.node 5 8 (.node 4 11 .leaf .leaf) .leaf))
  | .zavim => (.node 2 3 (.node 1 4 (.node 0 6 .leaf .leaf) .leaf) (.node 4 12 (.node 3 7 .leaf .leaf) .leaf))
  | .tevulYom => (.node 2 6 (.node 1 8 (.node 0 5 .leaf .leaf) .leaf) (.node 3 7 .leaf .leaf))
  | .yadayim => (.node 2 5 (.node 1 4 (.node 0 5 .leaf .leaf) .leaf) (.node 3 8 .leaf .leaf))
  | .oktzin => (.node 1 10 (.node 0 6 .leaf .leaf) (.node 2 12 .leaf .leaf))

theorem total_mishnah_chapters : (allMishnahTractates.map (fun m => (chaptersOf m).length)).foldl (· + ·) 0 = 525 := by
  decide +kernel

theorem total_mishnah_units : (allMishnahTractates.map (fun m => (chaptersOf m).foldl (· + ·) 0)).foldl (· + ·) 0 = 4192 := by
  decide +kernel

end Talmud.Index.Mishnah
