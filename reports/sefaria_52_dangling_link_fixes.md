# Kernel-Verified Repairs for All 52 Dangling Sefaria Links

Layer 1 verification of Sefaria's primary Bavli link graph against the Masoretic Tanakh and Mishnah coordinate trees isolated **52 out-of-bounds references** out of 55,600 total primary links (55,548 valid, 52 invalid).

All 52 broken links have been textually traced against the underlying Hebrew Talmud passages and formally verified in `Talmud/Refs/Repairs.lean` under Lean 4.36.0 (`decide +kernel`, zero custom axioms): every original target is proved invalid (`= false`), and every repaired target is proved valid (`= true`), bringing the repaired corpus to **55,600 / 55,600 (100%) valid primary links**.

## Breakdown by Error Type

- **Chapter/verse typos:** 26
- **Christian vs. Masoretic versification offsets:** 13 (11 in Exodus 20, plus Nehemiah 7:73 and Jeremiah 30:25)
- **Wrong biblical book:** 12
- **Merged chapter pair:** 1 (Eruvin 32a:7 merging Leviticus 12 and 15 into Leviticus 12:15)

## Action Needed Upstream in Sefaria

- **Delete broken duplicate (`delete_duplicate`):** 49 links (the exact correct Masoretic/Mishnah link is already present on the same segment in Sefaria)
- **Replace with missing valid target (`replace`):** 3 links (Eruvin 32a:7, Pesachim 96a:22, and Yoma 47a:10)

## Complete Table of All 52 Repairs

| # | Talmud Passage | Broken Target | Repaired Target | Error Type | Sefaria Action | Notes |
|---:|---|---|---|---|---|---|
| 1 | Arakhin 17a:3 | Psalms 24:16 | Psalms 24:6 | chapter_verse_typo | delete_duplicate | Psalms 24 has 10 verses; valid Psalms 24:6 already linked on segment |
| 2 | Arakhin 30a:19 | Leviticus 21:50 | Leviticus 25:50 | chapter_verse_typo | delete_duplicate | Leviticus 21 has 24 verses; valid Leviticus 25:50 already linked on segment |
| 3 | Avodah Zarah 17a:2 | Micah 1:17 | Micah 1:7 | chapter_verse_typo | delete_duplicate | Micah 1 has 16 verses; valid Micah 1:7 already linked on segment |
| 4 | Avodah Zarah 18b:14 | Proverbs 2:24 | Proverbs 21:24 | chapter_verse_typo | delete_duplicate | Proverbs 2 has 22 verses; valid Proverbs 21:24 already linked on segment |
| 5 | Avodah Zarah 18b:15 | Proverbs 2:24 | Proverbs 21:24 | chapter_verse_typo | delete_duplicate | Proverbs 2 has 22 verses; valid Proverbs 21:24 already linked on segment |
| 6 | Avodah Zarah 51a:22 | Leviticus 12:30 | Deuteronomy 12:30 | wrong_book | delete_duplicate | Leviticus 12 has 8 verses; valid Deuteronomy 12:30 already linked on segment |
| 7 | Bava Kamma 24a:3 | Leviticus 15:37 | Leviticus 15:33 | chapter_verse_typo | delete_duplicate | Leviticus 15 has 33 verses; valid Leviticus 15:33 already linked on segment |
| 8 | Bava Kamma 116b:14 | Numbers 25:55 | Leviticus 25:55 | wrong_book | delete_duplicate | Numbers 25 has 19 verses; valid Leviticus 25:55 already linked on segment |
| 9 | Bava Metzia 28a:18 | Nehemiah 7:73 | Nehemiah 7:72 | versification_offset | delete_duplicate | Christian Nehemiah 7:73 corresponds to Masoretic Nehemiah 7:72 (already linked) |
| 10 | Bava Metzia 59a:1 | Psalms 36:15 | Psalms 35:15 | chapter_verse_typo | delete_duplicate | Psalms 36 has 13 verses; valid Psalms 35:15 already linked on segment |
| 11 | Beitzah 8a:8 | Mishnah Bikkurim 4:9 | Mishnah Bikkurim 2:9 | chapter_verse_typo | delete_duplicate | Mishnah Bikkurim 4 has 5 mishnayot; valid Mishnah Bikkurim 2:9 already linked |
| 12 | Berakhot 6a:13 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 13 | Berakhot 58b:5 | Isaiah 50:12 | Jeremiah 50:12 | wrong_book | delete_duplicate | Isaiah 50 has 11 verses; valid Jeremiah 50:12 already linked on segment |
| 14 | Berakhot 63b:12 | Jeremiah 1:36 | Jeremiah 50:36 | chapter_verse_typo | delete_duplicate | Jeremiah 1 has 19 verses; valid Jeremiah 50:36 already linked on segment |
| 15 | Chagigah 27a:3 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 16 | Chullin 91a:22 | Genesis 33:24 | Genesis 32:25 | chapter_verse_typo | delete_duplicate | Genesis 33 has 20 verses; valid Genesis 32:25 already linked on segment |
| 17 | Eruvin 32a:7 | Leviticus 12:15 | Leviticus 12:6 | chapter_pair_merge | replace | Merged chapters 12 and 15 (childbirth and ziva offerings); Leviticus 12 has 8 verses, offering law is Leviticus 12:6 |
| 18 | Gittin 47a:8 | Psalms 115:116 | Psalms 115:16 | chapter_verse_typo | delete_duplicate | Psalms 115 has 18 verses; valid Psalms 115:16 already linked on segment |
| 19 | Horayot 11a:20 | Leviticus 17:19 | Deuteronomy 17:19 | wrong_book | delete_duplicate | Leviticus 17 has 16 verses; valid Deuteronomy 17:19 already linked on segment |
| 20 | Ketubot 111a:9 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 21 | Ketubot 112a:8 | Genesis 13:22 | Numbers 13:22 | wrong_book | delete_duplicate | Genesis 13 has 18 verses; valid Numbers 13:22 already linked on segment |
| 22 | Kiddushin 30a:11 | Psalms 74:38 | Psalms 78:38 | chapter_verse_typo | delete_duplicate | Psalms 74 has 23 verses; valid Psalms 78:38 already linked on segment |
| 23 | Kiddushin 70b:13 | Jeremiah 30:25 | Jeremiah 31:1 | versification_offset | delete_duplicate | Christian Jeremiah 30:25 corresponds to Masoretic Jeremiah 31:1 (already linked) |
| 24 | Kiddushin 80b:11 | Ecclesiastes 3:39 | Lamentations 3:39 | wrong_book | delete_duplicate | Ecclesiastes 3 has 22 verses; valid Lamentations 3:39 already linked on segment |
| 25 | Makkot 12a:13 | Numbers 35:36 | Numbers 35:26 | chapter_verse_typo | delete_duplicate | Numbers 35 has 34 verses; valid Numbers 35:26 already linked on segment |
| 26 | Megillah 10b:18 | Isaiah 54:22 | Isaiah 14:22 | chapter_verse_typo | delete_duplicate | Isaiah 54 has 17 verses; valid Isaiah 14:22 already linked on segment |
| 27 | Megillah 10b:28 | Esther 8:20 | Esther 8:2 | chapter_verse_typo | delete_duplicate | Esther 8 has 17 verses; valid Esther 8:2 already linked on segment |
| 28 | Megillah 20b:4 | Nehemiah 4:25 | Nehemiah 4:15 | chapter_verse_typo | delete_duplicate | Nehemiah 4 has 17 verses; valid Nehemiah 4:15-16 already linked on segment |
| 29 | Megillah 27a:15 | Jeremiah 45:18 | Isaiah 45:18 | wrong_book | delete_duplicate | Jeremiah 45 has 5 verses; valid Isaiah 45:18 already linked on segment |
| 30 | Nazir 45a:10 | Exodus 20:26 | Exodus 20:23 | versification_offset | delete_duplicate | Christian Exodus 20:26 corresponds to Masoretic Exodus 20:23 (already linked) |
| 31 | Nazir 45a:11 | Exodus 20:26 | Exodus 20:23 | versification_offset | delete_duplicate | Christian Exodus 20:26 corresponds to Masoretic Exodus 20:23 (already linked) |
| 32 | Niddah 65a:9 | Psalms 12:21 | Proverbs 12:21 | wrong_book | delete_duplicate | Psalms 12 has 9 verses; valid Proverbs 12:21 already linked on segment |
| 33 | Pesachim 96a:22 | Numbers 9:46 | Exodus 12:46 | wrong_book | replace | Numbers 9 has 23 verses; blended Numbers 9:12 (already linked) with Exodus 12:46 (Pesach bone-breaking prohibition) |
| 34 | Sanhedrin 7b:12 | Exodus 20:26 | Exodus 20:23 | versification_offset | delete_duplicate | Christian Exodus 20:26 corresponds to Masoretic Exodus 20:23 (already linked) |
| 35 | Sanhedrin 58b:25 | Genesis 8:23 | Genesis 8:22 | chapter_verse_typo | delete_duplicate | Genesis 8 has 22 verses; valid Genesis 8:22 already linked on segment |
| 36 | Sanhedrin 92b:1 | Isaiah 48:31 | Isaiah 40:31 | chapter_verse_typo | delete_duplicate | Isaiah 48 has 22 verses; valid Isaiah 40:31 already linked on segment |
| 37 | Sanhedrin 103b:12 | Psalms 115:116 | Psalms 115:16 | chapter_verse_typo | delete_duplicate | Psalms 115 has 18 verses; valid Psalms 115:16 already linked on segment |
| 38 | Sanhedrin 105a:6 | Isaiah 28:56 | Isaiah 28:26 | chapter_verse_typo | delete_duplicate | Isaiah 28 has 29 verses; valid Isaiah 28:26 already linked on segment |
| 39 | Sanhedrin 107b:2 | Psalms 87:17 | Psalms 86:17 | chapter_verse_typo | delete_duplicate | Psalms 87 has 7 verses; valid Psalms 86:17 already linked on segment |
| 40 | Sanhedrin 108b:3 | Esther 10:7 | Esther 7:10 | chapter_verse_typo | delete_duplicate | Esther 10 has 3 verses (chapter/verse swapped); valid Esther 7:10 already linked |
| 41 | Sotah 27a:10 | Leviticus 5:29 | Numbers 5:29 | wrong_book | delete_duplicate | Leviticus 5 has 26 verses; valid Numbers 5:29 already linked on segment |
| 42 | Sotah 37a:4 | Psalms 60:16 | Psalms 69:16 | chapter_verse_typo | delete_duplicate | Psalms 60 has 14 verses; valid Psalms 69:16 already linked on segment |
| 43 | Sotah 38a:11 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 44 | Sukkah 53a:3 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 45 | Taanit 8a:16 | Psalms 99:11 | Psalms 90:11 | chapter_verse_typo | delete_duplicate | Psalms 99 has 9 verses; valid Psalms 90:11 already linked on segment |
| 46 | Yevamot 117a:17 | Psalms 27:19 | Proverbs 27:19 | wrong_book | delete_duplicate | Psalms 27 has 14 verses; valid Proverbs 27:19 already linked on segment |
| 47 | Yoma 9a:4 | Psalms 10:27 | Proverbs 10:27 | wrong_book | delete_duplicate | Psalms 10 has 18 verses; valid Proverbs 10:27 already linked on segment |
| 48 | Yoma 47a:10 | Psalms 133:9 | Psalms 18:40 | chapter_verse_typo | replace | Psalms 133 has 3 verses; garbled Psalms 18:33/18:39 (Christian) -> Masoretic Psalms 18:40 (parallel to II Samuel 22:40) |
| 49 | Zevachim 58a:5 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 50 | Zevachim 58a:10 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 51 | Zevachim 59a:11 | Exodus 20:24 | Exodus 20:21 | versification_offset | delete_duplicate | Christian Exodus 20:24 corresponds to Masoretic Exodus 20:21 (already linked) |
| 52 | Zevachim 95a:4 | Exodus 28:72 | Exodus 28:32 | chapter_verse_typo | delete_duplicate | Exodus 28 has 43 verses; valid Exodus 28:32 already linked on segment |
