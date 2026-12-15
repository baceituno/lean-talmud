import Talmud.Semantics.Mitzvot
import Talmud.Semantics.Shabbat
import Talmud.Semantics.Kashrut
import Talmud.Semantics.BerachotAndTefillah
import Talmud.Semantics.Moed
import Talmud.Semantics.FamilyStatus
import Talmud.Semantics.CivilLaw
import Talmud.Semantics.TempleAndPurity
import Talmud.Semantics.EthicsAndNoahide

/-!
# Headline Formal Theorems Across All 9 New Halakha and Torah Kernels

Every theorem below is verified directly by Lean 4.36.0 (`decide +kernel`) with no placeholders
or custom axioms.
-/

namespace Talmud.Semantics.Sugyot.HalakhaFoundations

-- 1. Mitzvot (Makkot 23b, Kiddushin 29a)
theorem taryag_partition :
    Talmud.Semantics.Mitzvot.positiveMitzvotCount +
    Talmud.Semantics.Mitzvot.negativeMitzvotCount =
    Talmud.Semantics.Mitzvot.totalTorahMitzvot := by
  decide +kernel

theorem shema_anchor_valid_in_tanakh :
    Talmud.Semantics.Mitzvot.validPentateuchAnchor .deuteronomy 6 4 = true := by
  decide +kernel

-- 2. Shabbat (Mishnah Shabbat 7:2, 73a; Shabbat 2a, 6a; Yoma 85b)
theorem exactly_thirty_nine_melachot :
    Talmud.Semantics.Shabbat.allMelachot.length = 39 := by
  decide +kernel

theorem pikuach_nefesh_overrides_all_shabbat_intents :
    ∀ s ∈ ([.rYehudah, .rShimon] : List Talmud.Semantics.Shabbat.ShabbatShitta),
    ∀ i ∈ ([.standardIntended, .einahTzrichahLegufah, .davarSheinoMitkaven,
            .pesikReisha, .pesikReishaDeloNichaLei, .mekalkel, .shinui,
            .shenayimSheasuha] : List Talmud.Semantics.Shabbat.MelachaIntent),
      Talmud.Semantics.Shabbat.evaluateMelacha s i true = .requiredPikuachNefesh := by
  decide +kernel

theorem carrying_private_to_public_torah_liable :
    Talmud.Semantics.Shabbat.evaluateCarry .reshutHayachid .reshutHarabim false true false false =
      .torahLiable := by
  decide +kernel

theorem rShimon_vs_rYehudah_unintended_act :
    Talmud.Semantics.Shabbat.evaluateMelacha .rShimon .davarSheinoMitkaven false = .permitted ∧
    Talmud.Semantics.Shabbat.evaluateMelacha .rYehudah .davarSheinoMitkaven false = .rabbinicProhibition := by
  decide +kernel

-- 3. Kashrut (Leviticus 11, Chullin 59a, 97a–115b)
theorem plain_water_is_kosher_pareve :
    Talmud.Semantics.Kashrut.evaluateFoodKosher Talmud.Semantics.Kashrut.plainWater =
      .kosherPareve := by
  decide +kernel

theorem mammal_requires_both_signs :
    Talmud.Semantics.Kashrut.mammalSpeciesKosher ⟨true, true⟩ = true ∧
    Talmud.Semantics.Kashrut.mammalSpeciesKosher ⟨true, false⟩ = false ∧
    Talmud.Semantics.Kashrut.mammalSpeciesKosher ⟨false, true⟩ = false := by
  decide +kernel

theorem bitul_fails_on_beriah_and_davar_sheyesh_lo_matirin :
    ∀ s ∈ ([.chachamim, .rYehudah] : List Talmud.Semantics.Kashrut.BitulShitta),
      Talmud.Semantics.Kashrut.mixturePermitted s ⟨1000, 1, false, true, false, false, false⟩ = false ∧
      Talmud.Semantics.Kashrut.mixturePermitted s ⟨1000, 1, false, false, true, false, false⟩ = false := by
  decide +kernel

-- 4. Berachot and Tefillah (Berakhot 44a, Megillah 23b)
theorem water_blessing_depends_on_thirst :
    Talmud.Semantics.BerachotAndTefillah.firstBlessingOf .waterForThirst = .shehakol ∧
    Talmud.Semantics.BerachotAndTefillah.firstBlessingOf .waterNotForThirst = .none := by
  decide +kernel

theorem kaddish_requires_ten_not_nine :
    Talmud.Semantics.BerachotAndTefillah.liturgicalActPermitted .kaddish 9 = false ∧
    Talmud.Semantics.BerachotAndTefillah.liturgicalActPermitted .kaddish 10 = true := by
  decide +kernel

-- 5. Moed (Beitzah 12a, Sukkah 2a, Shabbat 21b)
theorem yom_kippur_forbids_all_yomtov_acts :
    ∀ s ∈ ([.beitHillel, .beitShammai] : List Talmud.Semantics.Moed.YomTovShitta),
    ∀ a ∈ ([.foodPrepOchelNefesh, .carryingNotForFood, .transferExistingFire,
            .createNewFire, .buildingOrWriting] : List Talmud.Semantics.Moed.YomTovAct),
      Talmud.Semantics.Moed.yomTovActPermitted s .yomKippur a = false := by
  decide +kernel

theorem chanukah_total_lights_equal_both_shittot :
    ([1, 2, 3, 4, 5, 6, 7, 8].map (Talmud.Semantics.Moed.chanukahLights .beitHillel)).foldl (· + ·) 0 = 36 ∧
    ([1, 2, 3, 4, 5, 6, 7, 8].map (Talmud.Semantics.Moed.chanukahLights .beitShammai)).foldl (· + ·) 0 = 36 := by
  decide +kernel

-- 6. FamilyStatus (Kiddushin 68a, Yevamot 2a)
theorem kiddushin_void_on_karet_valid_on_lavim :
    Talmud.Semantics.FamilyStatus.evaluateKiddushin .beitHillel ⟨.kesef, 1, true, true, .chayaveiKaret⟩ = .void ∧
    Talmud.Semantics.FamilyStatus.evaluateKiddushin .beitHillel ⟨.kesef, 1, true, true, .chayaveiLavim⟩ = .validButProhibited := by
  decide +kernel

-- 7. CivilLaw (Bava Metzia 21b, 49b, 93a; Sanhedrin 17a)
theorem bealav_imo_exempts_all_guardians :
    ∀ s ∈ ([.rYehudah, .rMeir] : List Talmud.Semantics.CivilLaw.GuardianShitta),
    ∀ g ∈ ([.shomerChinam, .shomerSachar, .socher, .shoel] : List Talmud.Semantics.CivilLaw.GuardianType),
    ∀ e ∈ ([.peshiah, .geneivahVeaveidah, .ones, .meitahMachmatMelacha] : List Talmud.Semantics.CivilLaw.LossEvent),
      Talmud.Semantics.CivilLaw.guardianLiable s g e true = false := by
  decide +kernel

theorem sanhedrin_unanimous_guilty_acquits :
    Talmud.Semantics.CivilLaw.capitalConvictionValid 23 23 = false ∧
    Talmud.Semantics.CivilLaw.capitalConvictionValid 23 13 = true ∧
    Talmud.Semantics.CivilLaw.capitalConvictionValid 23 12 = false := by
  decide +kernel

theorem onaah_exact_sixth_boundaries :
    Talmud.Semantics.CivilLaw.evaluateOnaah 60 69 = .validNoRefund ∧
    Talmud.Semantics.CivilLaw.evaluateOnaah 60 70 = .validRefundDifference ∧
    Talmud.Semantics.CivilLaw.evaluateOnaah 60 71 = .voidableSale := by
  decide +kernel

-- 8. TempleAndPurity (Pesachim 14a, Sotah 29a)
theorem tumah_depth_separation_chullin_terumah_kodesh :
    Talmud.Semantics.TempleAndPurity.transmitTumah .sheni .chullinFood = .tahor ∧
    Talmud.Semantics.TempleAndPurity.transmitTumah .sheni .terumahFood = .shlishi ∧
    Talmud.Semantics.TempleAndPurity.transmitTumah .shlishi .terumahFood = .tahor ∧
    Talmud.Semantics.TempleAndPurity.transmitTumah .shlishi .kodeshFood = .revii := by
  decide +kernel

-- 9. EthicsAndNoahide (Sanhedrin 56a, 74a; Arakhin 15b)
theorem seven_noahide_laws_count :
    Talmud.Semantics.EthicsAndNoahide.allNoahideLaws.length = 7 := by
  decide +kernel

theorem three_cardinal_sins_always_martyrdom :
    ∀ t ∈ ([.idolatry, .forbiddenRelations, .murder] : List Talmud.Semantics.EthicsAndNoahide.CoercedTransgression),
      Talmud.Semantics.EthicsAndNoahide.evaluatePikuachNefesh t ⟨false, false, true⟩ = .giveLifeMartyrdom := by
  decide +kernel

theorem private_coercion_shabbat_and_kashrut_must_live :
    Talmud.Semantics.EthicsAndNoahide.evaluatePikuachNefesh .shabbatDesecration ⟨false, false, true⟩ = .violateAndLive ∧
    Talmud.Semantics.EthicsAndNoahide.evaluatePikuachNefesh .eatingNonKosher ⟨false, false, true⟩ = .violateAndLive := by
  decide +kernel

-- 10. Everyday Practical Halakha — All 4 Turim (SA OC / YD / EH / CM)
theorem utensil_ben_yomo_hot_meat_pot_prohibits_dairy_food :
    Talmud.Semantics.Kashrut.evaluateUtensilTransfer
      ⟨.ashkenaziRema, .metal, .meat, .dairy, true, .kliRishon, false, false, false, false, false⟩ =
      .forbidden := by
  decide +kernel

theorem utensil_aino_ben_yomo_non_sharp_food_permitted_bediavad :
    Talmud.Semantics.Kashrut.evaluateUtensilTransfer
      ⟨.ashkenaziRema, .metal, .meat, .dairy, false, .kliRishon, false, false, false, false, false⟩ =
      .permittedBediavad := by
  decide +kernel

theorem earthenware_cannot_be_kashered_metal_boiled_needs_hagalah :
    Talmud.Semantics.Kashrut.kasheringMethodOf .ashkenaziRema .earthenware .kliRishon = .cannotBeKashered ∧
    Talmud.Semantics.Kashrut.kasheringMethodOf .ashkenaziRema .metal .kliRishon = .hagalahBoilingSubmersion ∧
    Talmud.Semantics.Kashrut.kasheringMethodOf .sephardiMechaber .glass .kliRishon = .coldRinse := by
  decide +kernel

theorem tevilat_keilim_metal_requires_blessing_wood_exempt :
    Talmud.Semantics.Kashrut.tevilatKeilimRequirement .metal = .requiredTorahWithBracha ∧
    Talmud.Semantics.Kashrut.tevilatKeilimRequirement .wood = .exempt := by
  decide +kernel

theorem meat_to_milk_waiting_customs_and_bishul_akum :
    Talmud.Semantics.Kashrut.canEatMilkAfterMeat .rambamShulchanAruch6h 6 = true ∧
    Talmud.Semantics.Kashrut.canEatMilkAfterMeat .rambamShulchanAruch6h 5 = false ∧
    Talmud.Semantics.Kashrut.bishulAkumPermitted .ashkenaziRema .royalTableInedibleRaw false true = true ∧
    Talmud.Semantics.Kashrut.bishulAkumPermitted .sephardiMechaber .royalTableInedibleRaw false true = false := by
  decide +kernel

theorem shabbat_cooking_ein_bishul_achar_bishul_and_borer :
    Talmud.Semantics.Shabbat.evaluateShabbatCooking .ashkenaziRema .kliSheni .fullyCookedDry false false = .permitted ∧
    Talmud.Semantics.Shabbat.evaluateShabbatCooking .ashkenaziRema .kliRishonOffFire .fullyCookedLiquid false false = .torahLiable ∧
    Talmud.Semantics.Shabbat.evaluateShabbatCooking .sephardiMechaber .kliRishonOffFire .fullyCookedLiquid false false = .permitted ∧
    Talmud.Semantics.Shabbat.borerPermitted true true true = true ∧
    Talmud.Semantics.Shabbat.borerPermitted false true true = false := by
  decide +kernel

theorem berachot_bediavad_and_mezuzah_rules :
    Talmud.Semantics.BerachotAndTefillah.blessingCoversBediavad .shehakol .haetz = true ∧
    Talmud.Semantics.BerachotAndTefillah.blessingCoversBediavad .haadamah .haetz = true ∧
    Talmud.Semantics.BerachotAndTefillah.blessingCoversBediavad .haetz .haadamah = false ∧
    Talmud.Semantics.BerachotAndTefillah.mezuzahRequired ⟨true, true, true, true, true⟩ = false := by
  decide +kernel

theorem moed_arba_minim_shofar_and_megillah :
    Talmud.Semantics.Moed.arbaMinimValid ⟨true, true, 3, 2, false, true, true⟩ = false ∧
    Talmud.Semantics.Moed.arbaMinimValid ⟨true, true, 3, 2, false, false, true⟩ = true ∧
    Talmud.Semantics.Moed.shofarPermittedAndValid true true true false = false ∧
    Talmud.Semantics.Moed.megillahReadingAdarDay true = 15 := by
  decide +kernel

theorem family_niddah_yichud_and_agunah :
    Talmud.Semantics.FamilyStatus.niddahPurificationComplete ⟨true, true, 7, true⟩ = true ∧
    Talmud.Semantics.FamilyStatus.yichudPermitted false false false false = false ∧
    Talmud.Semantics.FamilyStatus.agunahTestimonySufficient 1 = true ∧
    Talmud.Semantics.FamilyStatus.childIsMamzer false false = false := by
  decide +kernel

theorem civil_kinyan_ribbit_theft_and_pruzbul :
    Talmud.Semantics.CivilLaw.kinyanValid .realEstateKarka .kesefMoney = true ∧
    Talmud.Semantics.CivilLaw.kinyanValid .movableMetaltelin .kesefMoney = false ∧
    Talmud.Semantics.CivilLaw.evaluateRibbit true false true false = .torahRibbitKetzutzah ∧
    Talmud.Semantics.CivilLaw.evaluateRibbit true true true false = .permitted ∧
    Talmud.Semantics.CivilLaw.theftRestitutionMultiplier .oxSlaughteredOrSold false = 5 ∧
    Talmud.Semantics.CivilLaw.theftRestitutionMultiplier .oxSlaughteredOrSold true = 1 ∧
    Talmud.Semantics.CivilLaw.loanSurvivesShemittah true false false = true := by
  decide +kernel

theorem ethics_kibbud_av_shatnez_avelut_and_challah :
    Talmud.Semantics.EthicsAndNoahide.mustObeyParentCommand true = false ∧
    Talmud.Semantics.EthicsAndNoahide.isShatnez .sheepWool .linenFlax = true ∧
    Talmud.Semantics.EthicsAndNoahide.isShatnez .sheepWool .cotton = false ∧
    Talmud.Semantics.EthicsAndNoahide.requiredMourningDays .fatherOrMother = 365 ∧
    Talmud.Semantics.TempleAndPurity.evaluateChallah true true 1700 = .separateWithBlessing ∧
    Talmud.Semantics.TempleAndPurity.vowAnnulmentValid false 3 true = true := by
  decide +kernel

-- 11. Extended Shulchan Aruch & Mishneh Torah Coverage (Wave 2 — All 4 Turim)
theorem shabbat_electricity_medicine_kiddush_and_knots :
    Talmud.Semantics.Shabbat.evaluateShabbatElectricity .turnOnIncandescentBulb false = .torahLiable ∧
    Talmud.Semantics.Shabbat.evaluateShabbatElectricity .preShabbatTimerShaonShabbat false = .permitted ∧
    Talmud.Semantics.Shabbat.evaluateShabbatElectricity .turnOnIncandescentBulb true = .requiredPikuachNefesh ∧
    Talmud.Semantics.Shabbat.takingMedicineOnShabbatPermitted .bedriddenOrWholeBodyNonFatal false = true ∧
    Talmud.Semantics.Shabbat.takingMedicineOnShabbatPermitted .minorAcheMeichush false = false ∧
    Talmud.Semantics.Shabbat.havdalahRequiresSpicesAndFire true = true ∧
    Talmud.Semantics.Shabbat.havdalahRequiresSpicesAndFire false = false ∧
    Talmud.Semantics.Shabbat.knotOnShabbatPermitted true true = false := by
  decide +kernel

theorem berachot_zimun_aliyot_omissions_and_hagomel :
    Talmud.Semantics.BerachotAndTefillah.evaluateZimun 10 0 = .zimunWithGodsName ∧
    Talmud.Semantics.BerachotAndTefillah.evaluateZimun 3 0 = .standardZimun ∧
    Talmud.Semantics.BerachotAndTefillah.requiredAliyotCount .shabbatMorning = 7 ∧
    Talmud.Semantics.BerachotAndTefillah.omissionRequiresRepeatingAmidah .yaalehVeYavoRoshChodeshMaariv = false ∧
    Talmud.Semantics.BerachotAndTefillah.omissionRequiresRepeatingAmidah .yaalehVeYavoRoshChodeshShacharit = true ∧
    Talmud.Semantics.BerachotAndTefillah.omissionRequiresRepeatingAmidah .alHaNissimChanukahOrPurim = false ∧
    Talmud.Semantics.BerachotAndTefillah.birkatHaGomelRequired .desertOrIntercityFlight true = true := by
  decide +kernel

theorem moed_chanukah_bulb_pesach_purim_and_eruv_tavshilin :
    Talmud.Semantics.Moed.chanukahLampValid .electricBulb true true = false ∧
    Talmud.Semantics.Moed.chanukahLampValid .oliveOilAndWick true true = true ∧
    Talmud.Semantics.Moed.chametzAfterPesachPermitted true false = false ∧
    Talmud.Semantics.Moed.megillahReadingValid false true = false ∧
    Talmud.Semantics.Moed.purimGiftsValid 2 1 2 = true ∧
    Talmud.Semantics.Moed.cookingOnYomTovForShabbatPermitted false true = false ∧
    Talmud.Semantics.Moed.nineDaysActPermitted .eatingMeatOrWine true = true ∧
    Talmud.Semantics.Moed.nineDaysActPermitted .eatingMeatOrWine false = false := by
  decide +kernel

theorem kashrut_eggs_insects_fish_marit_ayin_and_ovens :
    Talmud.Semantics.Kashrut.eggWithBloodSpotPermitted .sephardiMechaber false true = true ∧
    Talmud.Semantics.Kashrut.eggWithBloodSpotPermitted .ashkenaziRema false true = false ∧
    Talmud.Semantics.Kashrut.producePermittedWithoutChecking false true = true ∧
    Talmud.Semantics.Kashrut.fishAndMeatTogetherPermitted true false = false ∧
    Talmud.Semantics.Kashrut.fishAndDairyTogetherPermitted .ashkenaziRema = true ∧
    Talmud.Semantics.Kashrut.fishAndDairyTogetherPermitted .sephardiMechaber = false ∧
    Talmud.Semantics.Kashrut.sharedOvenUsePermitted true false true = false ∧
    Talmud.Semantics.Kashrut.sharedOvenUsePermitted true true false = true := by
  decide +kernel

theorem family_kohen_marriage_pru_urvu_ketamim_and_cherem :
    Talmud.Semantics.FamilyStatus.kohenMarriagePermitted false .widowAlmanah = true ∧
    Talmud.Semantics.FamilyStatus.kohenMarriagePermitted true .widowAlmanah = false ∧
    Talmud.Semantics.FamilyStatus.kohenMarriagePermitted false .divorceeGerushah = false ∧
    Talmud.Semantics.FamilyStatus.canRemarryOwnExWife true false = false ∧
    Talmud.Semantics.FamilyStatus.pruURvuFulfilled 1 1 = true ∧
    Talmud.Semantics.FamilyStatus.ketemRendersNiddah false true true false = false ∧
    Talmud.Semantics.FamilyStatus.cheremRabbeinuGershomPermitted true false false = false := by
  decide +kernel

theorem civil_bal_talin_bar_metzra_oaths_and_arkaot :
    Talmud.Semantics.CivilLaw.balTalinViolated true true false false = true ∧
    Talmud.Semantics.CivilLaw.barMetzraRightApplies true true true false = true ∧
    Talmud.Semantics.CivilLaw.requiredCourtOath true false false = .torahOathModehBemiktzat ∧
    Talmud.Semantics.CivilLaw.secularCourtLitigationPermitted true false = false ∧
    Talmud.Semantics.CivilLaw.secularCourtLitigationPermitted true true = true ∧
    Talmud.Semantics.CivilLaw.commercialCompetitionPermitted false false = true ∧
    Talmud.Semantics.CivilLaw.canCompelPrivacyWall true 3 = true := by
  decide +kernel

theorem ethics_kohen_tumah_brit_milah_pidyon_haben_and_shaving :
    Talmud.Semantics.EthicsAndNoahide.kohenMayDefileForDeceased false .brotherInLawOrOtherRelative = false ∧
    Talmud.Semantics.EthicsAndNoahide.kohenMayDefileForDeceased false .fatherOrMother = true ∧
    Talmud.Semantics.EthicsAndNoahide.kohenMayDefileForDeceased true .metMitzvahUnattendedCorpse = true ∧
    Talmud.Semantics.EthicsAndNoahide.britMilahOverridesShabbat true true true true = true ∧
    Talmud.Semantics.EthicsAndNoahide.britMilahOverridesShabbat true true false true = false ∧
    Talmud.Semantics.EthicsAndNoahide.pidyonHaBenRequired true true false true = false ∧
    Talmud.Semantics.EthicsAndNoahide.shavingBeardCornersPermitted .straightRazorBlade = false ∧
    Talmud.Semantics.EthicsAndNoahide.mustRiseForElderOrSage false 72 true = true := by
  decide +kernel

theorem temple_bikkurim_nazir_oaths_and_meilah :
    Talmud.Semantics.TempleAndPurity.isBikkurimSpecies .grapes = true ∧
    Talmud.Semantics.TempleAndPurity.isBikkurimSpecies .applesOrOtherFruit = false ∧
    Talmud.Semantics.TempleAndPurity.standardNazirDays 0 = 30 ∧
    Talmud.Semantics.TempleAndPurity.nazirActPermitted .consumingGrapeOrWine = false ∧
    Talmud.Semantics.TempleAndPurity.nazirActPermitted .drinkingBeerOrAppleCider = true ∧
    Talmud.Semantics.TempleAndPurity.oathTakesEffectAsShevuatBitui true = false ∧
    Talmud.Semantics.TempleAndPurity.meilahObligated 1 true true = true := by
  decide +kernel

end Talmud.Semantics.Sugyot.HalakhaFoundations
