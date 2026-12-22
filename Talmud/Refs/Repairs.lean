import Talmud.Kernel.Refs
import Talmud.Index.Tanakh
import Talmud.Index.Mishnah
import Talmud.Bavli.All
import Talmud.Refs.All

/-! # Kernel-Verified Repairs for All 52 Dangling Sefaria Cross-References

Every entry maps one of the 52 out-of-bounds citations discovered in Layer 1
against Sefaria's raw primary link graph to its textually verified Masoretic
Tanakh or Mishnah target. Lean's kernel proves both that every original target
is invalid (`= false`) and that every repaired target is valid (`= true`). -/

namespace Talmud.Refs.Repairs

structure LinkRepair where
  sourceTractate : Tractate
  amudIdx        : Nat
  segIdx         : Nat
  originalTarget : RefTarget
  repairedTarget : RefTarget
  deriving DecidableEq, Repr

def all52Repairs : List LinkRepair :=
  [ ⟨.arakhin, 32, 3, .tanakh ⟨.psalms, 24, 16⟩, .tanakh ⟨.psalms, 24, 6⟩⟩  -- Arakhin 17a:3: Psalms 24:16 -> Psalms 24:6
  , ⟨.arakhin, 58, 19, .tanakh ⟨.leviticus, 21, 50⟩, .tanakh ⟨.leviticus, 25, 50⟩⟩  -- Arakhin 30a:19: Leviticus 21:50 -> Leviticus 25:50
  , ⟨.avodahZarah, 32, 2, .tanakh ⟨.micah, 1, 17⟩, .tanakh ⟨.micah, 1, 7⟩⟩  -- Avodah Zarah 17a:2: Micah 1:17 -> Micah 1:7
  , ⟨.avodahZarah, 35, 14, .tanakh ⟨.proverbs, 2, 24⟩, .tanakh ⟨.proverbs, 21, 24⟩⟩  -- Avodah Zarah 18b:14: Proverbs 2:24 -> Proverbs 21:24
  , ⟨.avodahZarah, 35, 15, .tanakh ⟨.proverbs, 2, 24⟩, .tanakh ⟨.proverbs, 21, 24⟩⟩  -- Avodah Zarah 18b:15: Proverbs 2:24 -> Proverbs 21:24
  , ⟨.avodahZarah, 100, 22, .tanakh ⟨.leviticus, 12, 30⟩, .tanakh ⟨.deuteronomy, 12, 30⟩⟩  -- Avodah Zarah 51a:22: Leviticus 12:30 -> Deuteronomy 12:30
  , ⟨.bavaKamma, 46, 3, .tanakh ⟨.leviticus, 15, 37⟩, .tanakh ⟨.leviticus, 15, 33⟩⟩  -- Bava Kamma 24a:3: Leviticus 15:37 -> Leviticus 15:33
  , ⟨.bavaKamma, 231, 14, .tanakh ⟨.numbers, 25, 55⟩, .tanakh ⟨.leviticus, 25, 55⟩⟩  -- Bava Kamma 116b:14: Numbers 25:55 -> Leviticus 25:55
  , ⟨.bavaMetzia, 54, 18, .tanakh ⟨.nehemiah, 7, 73⟩, .tanakh ⟨.nehemiah, 7, 72⟩⟩  -- Bava Metzia 28a:18: Nehemiah 7:73 -> Nehemiah 7:72
  , ⟨.bavaMetzia, 116, 1, .tanakh ⟨.psalms, 36, 15⟩, .tanakh ⟨.psalms, 35, 15⟩⟩  -- Bava Metzia 59a:1: Psalms 36:15 -> Psalms 35:15
  , ⟨.beitzah, 14, 8, .mishnah ⟨.bikkurim, 4, 9⟩, .mishnah ⟨.bikkurim, 2, 9⟩⟩  -- Beitzah 8a:8: Mishnah Bikkurim 4:9 -> Mishnah Bikkurim 2:9
  , ⟨.berakhot, 10, 13, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Berakhot 6a:13: Exodus 20:24 -> Exodus 20:21
  , ⟨.berakhot, 115, 5, .tanakh ⟨.isaiah, 50, 12⟩, .tanakh ⟨.jeremiah, 50, 12⟩⟩  -- Berakhot 58b:5: Isaiah 50:12 -> Jeremiah 50:12
  , ⟨.berakhot, 125, 12, .tanakh ⟨.jeremiah, 1, 36⟩, .tanakh ⟨.jeremiah, 50, 36⟩⟩  -- Berakhot 63b:12: Jeremiah 1:36 -> Jeremiah 50:36
  , ⟨.chagigah, 52, 3, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Chagigah 27a:3: Exodus 20:24 -> Exodus 20:21
  , ⟨.chullin, 180, 22, .tanakh ⟨.genesis, 33, 24⟩, .tanakh ⟨.genesis, 32, 25⟩⟩  -- Chullin 91a:22: Genesis 33:24 -> Genesis 32:25
  , ⟨.eruvin, 62, 7, .tanakh ⟨.leviticus, 12, 15⟩, .tanakh ⟨.leviticus, 12, 6⟩⟩  -- Eruvin 32a:7: Leviticus 12:15 -> Leviticus 12:6
  , ⟨.gittin, 92, 8, .tanakh ⟨.psalms, 115, 116⟩, .tanakh ⟨.psalms, 115, 16⟩⟩  -- Gittin 47a:8: Psalms 115:116 -> Psalms 115:16
  , ⟨.horayot, 20, 20, .tanakh ⟨.leviticus, 17, 19⟩, .tanakh ⟨.deuteronomy, 17, 19⟩⟩  -- Horayot 11a:20: Leviticus 17:19 -> Deuteronomy 17:19
  , ⟨.ketubot, 220, 9, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Ketubot 111a:9: Exodus 20:24 -> Exodus 20:21
  , ⟨.ketubot, 222, 8, .tanakh ⟨.genesis, 13, 22⟩, .tanakh ⟨.numbers, 13, 22⟩⟩  -- Ketubot 112a:8: Genesis 13:22 -> Numbers 13:22
  , ⟨.kiddushin, 58, 11, .tanakh ⟨.psalms, 74, 38⟩, .tanakh ⟨.psalms, 78, 38⟩⟩  -- Kiddushin 30a:11: Psalms 74:38 -> Psalms 78:38
  , ⟨.kiddushin, 139, 13, .tanakh ⟨.jeremiah, 30, 25⟩, .tanakh ⟨.jeremiah, 31, 1⟩⟩  -- Kiddushin 70b:13: Jeremiah 30:25 -> Jeremiah 31:1
  , ⟨.kiddushin, 159, 11, .tanakh ⟨.ecclesiastes, 3, 39⟩, .tanakh ⟨.lamentations, 3, 39⟩⟩  -- Kiddushin 80b:11: Ecclesiastes 3:39 -> Lamentations 3:39
  , ⟨.makkot, 22, 13, .tanakh ⟨.numbers, 35, 36⟩, .tanakh ⟨.numbers, 35, 26⟩⟩  -- Makkot 12a:13: Numbers 35:36 -> Numbers 35:26
  , ⟨.megillah, 19, 18, .tanakh ⟨.isaiah, 54, 22⟩, .tanakh ⟨.isaiah, 14, 22⟩⟩  -- Megillah 10b:18: Isaiah 54:22 -> Isaiah 14:22
  , ⟨.megillah, 19, 28, .tanakh ⟨.esther, 8, 20⟩, .tanakh ⟨.esther, 8, 2⟩⟩  -- Megillah 10b:28: Esther 8:20 -> Esther 8:2
  , ⟨.megillah, 39, 4, .tanakh ⟨.nehemiah, 4, 25⟩, .tanakh ⟨.nehemiah, 4, 15⟩⟩  -- Megillah 20b:4: Nehemiah 4:25 -> Nehemiah 4:15
  , ⟨.megillah, 52, 15, .tanakh ⟨.jeremiah, 45, 18⟩, .tanakh ⟨.isaiah, 45, 18⟩⟩  -- Megillah 27a:15: Jeremiah 45:18 -> Isaiah 45:18
  , ⟨.nazir, 88, 10, .tanakh ⟨.exodus, 20, 26⟩, .tanakh ⟨.exodus, 20, 23⟩⟩  -- Nazir 45a:10: Exodus 20:26 -> Exodus 20:23
  , ⟨.nazir, 88, 11, .tanakh ⟨.exodus, 20, 26⟩, .tanakh ⟨.exodus, 20, 23⟩⟩  -- Nazir 45a:11: Exodus 20:26 -> Exodus 20:23
  , ⟨.niddah, 128, 9, .tanakh ⟨.psalms, 12, 21⟩, .tanakh ⟨.proverbs, 12, 21⟩⟩  -- Niddah 65a:9: Psalms 12:21 -> Proverbs 12:21
  , ⟨.pesachim, 190, 22, .tanakh ⟨.numbers, 9, 46⟩, .tanakh ⟨.exodus, 12, 46⟩⟩  -- Pesachim 96a:22: Numbers 9:46 -> Exodus 12:46
  , ⟨.sanhedrin, 13, 12, .tanakh ⟨.exodus, 20, 26⟩, .tanakh ⟨.exodus, 20, 23⟩⟩  -- Sanhedrin 7b:12: Exodus 20:26 -> Exodus 20:23
  , ⟨.sanhedrin, 115, 25, .tanakh ⟨.genesis, 8, 23⟩, .tanakh ⟨.genesis, 8, 22⟩⟩  -- Sanhedrin 58b:25: Genesis 8:23 -> Genesis 8:22
  , ⟨.sanhedrin, 183, 1, .tanakh ⟨.isaiah, 48, 31⟩, .tanakh ⟨.isaiah, 40, 31⟩⟩  -- Sanhedrin 92b:1: Isaiah 48:31 -> Isaiah 40:31
  , ⟨.sanhedrin, 205, 12, .tanakh ⟨.psalms, 115, 116⟩, .tanakh ⟨.psalms, 115, 16⟩⟩  -- Sanhedrin 103b:12: Psalms 115:116 -> Psalms 115:16
  , ⟨.sanhedrin, 208, 6, .tanakh ⟨.isaiah, 28, 56⟩, .tanakh ⟨.isaiah, 28, 26⟩⟩  -- Sanhedrin 105a:6: Isaiah 28:56 -> Isaiah 28:26
  , ⟨.sanhedrin, 213, 2, .tanakh ⟨.psalms, 87, 17⟩, .tanakh ⟨.psalms, 86, 17⟩⟩  -- Sanhedrin 107b:2: Psalms 87:17 -> Psalms 86:17
  , ⟨.sanhedrin, 215, 3, .tanakh ⟨.esther, 10, 7⟩, .tanakh ⟨.esther, 7, 10⟩⟩  -- Sanhedrin 108b:3: Esther 10:7 -> Esther 7:10
  , ⟨.sotah, 52, 10, .tanakh ⟨.leviticus, 5, 29⟩, .tanakh ⟨.numbers, 5, 29⟩⟩  -- Sotah 27a:10: Leviticus 5:29 -> Numbers 5:29
  , ⟨.sotah, 72, 4, .tanakh ⟨.psalms, 60, 16⟩, .tanakh ⟨.psalms, 69, 16⟩⟩  -- Sotah 37a:4: Psalms 60:16 -> Psalms 69:16
  , ⟨.sotah, 74, 11, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Sotah 38a:11: Exodus 20:24 -> Exodus 20:21
  , ⟨.sukkah, 104, 3, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Sukkah 53a:3: Exodus 20:24 -> Exodus 20:21
  , ⟨.taanit, 14, 16, .tanakh ⟨.psalms, 99, 11⟩, .tanakh ⟨.psalms, 90, 11⟩⟩  -- Taanit 8a:16: Psalms 99:11 -> Psalms 90:11
  , ⟨.yevamot, 232, 17, .tanakh ⟨.psalms, 27, 19⟩, .tanakh ⟨.proverbs, 27, 19⟩⟩  -- Yevamot 117a:17: Psalms 27:19 -> Proverbs 27:19
  , ⟨.yoma, 16, 4, .tanakh ⟨.psalms, 10, 27⟩, .tanakh ⟨.proverbs, 10, 27⟩⟩  -- Yoma 9a:4: Psalms 10:27 -> Proverbs 10:27
  , ⟨.yoma, 92, 10, .tanakh ⟨.psalms, 133, 9⟩, .tanakh ⟨.psalms, 18, 40⟩⟩  -- Yoma 47a:10: Psalms 133:9 -> Psalms 18:40
  , ⟨.zevachim, 114, 5, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Zevachim 58a:5: Exodus 20:24 -> Exodus 20:21
  , ⟨.zevachim, 114, 10, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Zevachim 58a:10: Exodus 20:24 -> Exodus 20:21
  , ⟨.zevachim, 116, 11, .tanakh ⟨.exodus, 20, 24⟩, .tanakh ⟨.exodus, 20, 21⟩⟩  -- Zevachim 59a:11: Exodus 20:24 -> Exodus 20:21
  , ⟨.zevachim, 188, 4, .tanakh ⟨.exodus, 28, 72⟩, .tanakh ⟨.exodus, 28, 32⟩⟩  -- Zevachim 95a:4: Exodus 28:72 -> Exodus 28:32
  ]

theorem repairs_count : all52Repairs.length = 52 := by
  decide +kernel

theorem all_52_original_invalid :
    all52Repairs.all (fun r =>
      !(Ref.valid r.sourceTractate Talmud.Bavli.treeOf Talmud.Index.Mishnah.treeOf
          Talmud.Index.Tanakh.treeOf ⟨r.amudIdx, r.segIdx, .bavliLink, r.originalTarget⟩)) = true := by
  decide +kernel

theorem all_52_repaired_valid :
    all52Repairs.all (fun r =>
      Ref.valid r.sourceTractate Talmud.Bavli.treeOf Talmud.Index.Mishnah.treeOf
        Talmud.Index.Tanakh.treeOf ⟨r.amudIdx, r.segIdx, .bavliLink, r.repairedTarget⟩) = true := by
  decide +kernel

theorem repaired_corpus_total_valid :
    (allTractates.map Talmud.Refs.verifiedByTractate).foldl (· + ·) 0 + all52Repairs.length = 55600 := by
  decide +kernel

end Talmud.Refs.Repairs
