module

public import Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5Base

/-! Doubling-lane e = 5 (L = 64) kernel checks (part 70 of 72, range [14006, 19108), 114 prefixes). -/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

private theorem c_69_0 : checkPrefix17 14006 160 = true := by decide +kernel
private theorem c_69_1 : checkPrefix17 14007 160 = true := by decide +kernel
private theorem c_69_2 : checkPrefix17 14008 160 = true := by decide +kernel
private theorem c_69_3 : checkPrefix17 14009 160 = true := by decide +kernel
private theorem c_69_4 : checkPrefix17 14022 160 = true := by decide +kernel
private theorem c_69_5 : checkPrefix17 14023 160 = true := by decide +kernel
private theorem c_69_6 : checkPrefix17 14024 160 = true := by decide +kernel
private theorem c_69_7 : checkPrefix17 14025 160 = true := by decide +kernel
private theorem c_69_8 : checkPrefix17 14026 160 = true := by decide +kernel
private theorem c_69_9 : checkPrefix17 14027 160 = true := by decide +kernel
private theorem c_69_10 : checkPrefix17 14028 160 = true := by decide +kernel
private theorem c_69_11 : checkPrefix17 14029 160 = true := by decide +kernel
private theorem c_69_12 : checkPrefix17 14030 160 = true := by decide +kernel
private theorem c_69_13 : checkPrefix17 14033 160 = true := by decide +kernel
private theorem c_69_14 : checkPrefix17 14034 160 = true := by decide +kernel
private theorem c_69_15 : checkPrefix17 14035 160 = true := by decide +kernel
private theorem c_69_16 : checkPrefix17 14036 160 = true := by decide +kernel
private theorem c_69_17 : checkPrefix17 14037 160 = true := by decide +kernel
private theorem c_69_18 : checkPrefix17 14038 160 = true := by decide +kernel
private theorem c_69_19 : checkPrefix17 14039 160 = true := by decide +kernel
private theorem c_69_20 : checkPrefix17 14040 160 = true := by decide +kernel
private theorem c_69_21 : checkPrefix17 14041 160 = true := by decide +kernel
private theorem c_69_22 : checkPrefix17 14042 160 = true := by decide +kernel
private theorem c_69_23 : checkPrefix17 14043 160 = true := by decide +kernel
private theorem c_69_24 : checkPrefix17 14044 160 = true := by decide +kernel
private theorem c_69_25 : checkPrefix17 14051 160 = true := by decide +kernel
private theorem c_69_26 : checkPrefix17 14052 160 = true := by decide +kernel
private theorem c_69_27 : checkPrefix17 14107 160 = true := by decide +kernel
private theorem c_69_28 : checkPrefix17 14108 160 = true := by decide +kernel
private theorem c_69_29 : checkPrefix17 14115 160 = true := by decide +kernel
private theorem c_69_30 : checkPrefix17 14563 160 = true := by decide +kernel
private theorem c_69_31 : checkPrefix17 18724 160 = true := by decide +kernel
private theorem c_69_32 : checkPrefix17 18725 160 = true := by decide +kernel
private theorem c_69_33 : checkPrefix17 18726 160 = true := by decide +kernel
private theorem c_69_34 : checkPrefix17 18729 160 = true := by decide +kernel
private theorem c_69_35 : checkPrefix17 18730 160 = true := by decide +kernel
private theorem c_69_36 : checkPrefix17 18731 160 = true := by decide +kernel
private theorem c_69_37 : checkPrefix17 18732 160 = true := by decide +kernel
private theorem c_69_38 : checkPrefix17 18733 160 = true := by decide +kernel
private theorem c_69_39 : checkPrefix17 18738 160 = true := by decide +kernel
private theorem c_69_40 : checkPrefix17 18739 160 = true := by decide +kernel
private theorem c_69_41 : checkPrefix17 18740 160 = true := by decide +kernel
private theorem c_69_42 : checkPrefix17 18741 160 = true := by decide +kernel
private theorem c_69_43 : checkPrefix17 18742 160 = true := by decide +kernel
private theorem c_69_44 : checkPrefix17 18761 160 = true := by decide +kernel
private theorem c_69_45 : checkPrefix17 18762 160 = true := by decide +kernel
private theorem c_69_46 : checkPrefix17 18763 160 = true := by decide +kernel
private theorem c_69_47 : checkPrefix17 18764 160 = true := by decide +kernel
private theorem c_69_48 : checkPrefix17 18765 160 = true := by decide +kernel
private theorem c_69_49 : checkPrefix17 18770 160 = true := by decide +kernel
private theorem c_69_50 : checkPrefix17 18771 160 = true := by decide +kernel
private theorem c_69_51 : checkPrefix17 18772 160 = true := by decide +kernel
private theorem c_69_52 : checkPrefix17 18773 160 = true := by decide +kernel
private theorem c_69_53 : checkPrefix17 18774 160 = true := by decide +kernel
private theorem c_69_54 : checkPrefix17 18777 160 = true := by decide +kernel
private theorem c_69_55 : checkPrefix17 18778 160 = true := by decide +kernel
private theorem c_69_56 : checkPrefix17 18779 160 = true := by decide +kernel
private theorem c_69_57 : checkPrefix17 18788 160 = true := by decide +kernel
private theorem c_69_58 : checkPrefix17 18789 160 = true := by decide +kernel
private theorem c_69_59 : checkPrefix17 18790 160 = true := by decide +kernel
private theorem c_69_60 : checkPrefix17 18793 160 = true := by decide +kernel
private theorem c_69_61 : checkPrefix17 18794 160 = true := by decide +kernel
private theorem c_69_62 : checkPrefix17 18795 160 = true := by decide +kernel
private theorem c_69_63 : checkPrefix17 18796 160 = true := by decide +kernel
private theorem c_69_64 : checkPrefix17 18797 160 = true := by decide +kernel
private theorem c_69_65 : checkPrefix17 18834 160 = true := by decide +kernel
private theorem c_69_66 : checkPrefix17 18835 160 = true := by decide +kernel
private theorem c_69_67 : checkPrefix17 18836 160 = true := by decide +kernel
private theorem c_69_68 : checkPrefix17 18837 160 = true := by decide +kernel
private theorem c_69_69 : checkPrefix17 18838 160 = true := by decide +kernel
private theorem c_69_70 : checkPrefix17 18841 160 = true := by decide +kernel
private theorem c_69_71 : checkPrefix17 18842 160 = true := by decide +kernel
private theorem c_69_72 : checkPrefix17 18843 160 = true := by decide +kernel
private theorem c_69_73 : checkPrefix17 18852 160 = true := by decide +kernel
private theorem c_69_74 : checkPrefix17 18853 160 = true := by decide +kernel
private theorem c_69_75 : checkPrefix17 18854 160 = true := by decide +kernel
private theorem c_69_76 : checkPrefix17 18857 160 = true := by decide +kernel
private theorem c_69_77 : checkPrefix17 18858 160 = true := by decide +kernel
private theorem c_69_78 : checkPrefix17 18859 160 = true := by decide +kernel
private theorem c_69_79 : checkPrefix17 18860 160 = true := by decide +kernel
private theorem c_69_80 : checkPrefix17 18861 160 = true := by decide +kernel
private theorem c_69_81 : checkPrefix17 18866 160 = true := by decide +kernel
private theorem c_69_82 : checkPrefix17 18867 160 = true := by decide +kernel
private theorem c_69_83 : checkPrefix17 18868 160 = true := by decide +kernel
private theorem c_69_84 : checkPrefix17 18869 160 = true := by decide +kernel
private theorem c_69_85 : checkPrefix17 18870 160 = true := by decide +kernel
private theorem c_69_86 : checkPrefix17 19018 160 = true := by decide +kernel
private theorem c_69_87 : checkPrefix17 19019 160 = true := by decide +kernel
private theorem c_69_88 : checkPrefix17 19020 160 = true := by decide +kernel
private theorem c_69_89 : checkPrefix17 19021 160 = true := by decide +kernel
private theorem c_69_90 : checkPrefix17 19026 160 = true := by decide +kernel
private theorem c_69_91 : checkPrefix17 19027 160 = true := by decide +kernel
private theorem c_69_92 : checkPrefix17 19028 160 = true := by decide +kernel
private theorem c_69_93 : checkPrefix17 19029 160 = true := by decide +kernel
private theorem c_69_94 : checkPrefix17 19030 160 = true := by decide +kernel
private theorem c_69_95 : checkPrefix17 19033 160 = true := by decide +kernel
private theorem c_69_96 : checkPrefix17 19034 160 = true := by decide +kernel
private theorem c_69_97 : checkPrefix17 19035 160 = true := by decide +kernel
private theorem c_69_98 : checkPrefix17 19044 160 = true := by decide +kernel
private theorem c_69_99 : checkPrefix17 19045 160 = true := by decide +kernel
private theorem c_69_100 : checkPrefix17 19046 160 = true := by decide +kernel
private theorem c_69_101 : checkPrefix17 19049 160 = true := by decide +kernel
private theorem c_69_102 : checkPrefix17 19050 160 = true := by decide +kernel
private theorem c_69_103 : checkPrefix17 19051 160 = true := by decide +kernel
private theorem c_69_104 : checkPrefix17 19052 160 = true := by decide +kernel
private theorem c_69_105 : checkPrefix17 19053 160 = true := by decide +kernel
private theorem c_69_106 : checkPrefix17 19090 160 = true := by decide +kernel
private theorem c_69_107 : checkPrefix17 19091 160 = true := by decide +kernel
private theorem c_69_108 : checkPrefix17 19092 160 = true := by decide +kernel
private theorem c_69_109 : checkPrefix17 19093 160 = true := by decide +kernel
private theorem c_69_110 : checkPrefix17 19094 160 = true := by decide +kernel
private theorem c_69_111 : checkPrefix17 19097 160 = true := by decide +kernel
private theorem c_69_112 : checkPrefix17 19098 160 = true := by decide +kernel
private theorem c_69_113 : checkPrefix17 19099 160 = true := by decide +kernel

private def minList_69_0 : List Nat := [14006, 14007, 14008, 14009, 14022, 14023, 14024, 14025, 14026, 14027, 14028, 14029, 14030, 14033, 14034, 14035, 14036, 14037, 14038, 14039, 14040, 14041, 14042, 14043, 14044, 14051, 14052, 14107, 14108, 14115, 14563]
private theorem filt_69_0 : allFilteredInRange 14006 1024 minList_69_0 = true := by decide +kernel
private theorem sub_ok_69_0 : RangeOK 160 14006 1024 :=
  rangeOK_of_filtered 14006 1024 minList_69_0 filt_69_0 (forall_mem_cons c_69_0 (forall_mem_cons c_69_1 (forall_mem_cons c_69_2 (forall_mem_cons c_69_3 (forall_mem_cons c_69_4 (forall_mem_cons c_69_5 (forall_mem_cons c_69_6 (forall_mem_cons c_69_7 (forall_mem_cons c_69_8 (forall_mem_cons c_69_9 (forall_mem_cons c_69_10 (forall_mem_cons c_69_11 (forall_mem_cons c_69_12 (forall_mem_cons c_69_13 (forall_mem_cons c_69_14 (forall_mem_cons c_69_15 (forall_mem_cons c_69_16 (forall_mem_cons c_69_17 (forall_mem_cons c_69_18 (forall_mem_cons c_69_19 (forall_mem_cons c_69_20 (forall_mem_cons c_69_21 (forall_mem_cons c_69_22 (forall_mem_cons c_69_23 (forall_mem_cons c_69_24 (forall_mem_cons c_69_25 (forall_mem_cons c_69_26 (forall_mem_cons c_69_27 (forall_mem_cons c_69_28 (forall_mem_cons c_69_29 (forall_mem_cons c_69_30 (forall_mem_nil))))))))))))))))))))))))))))))))

private def minList_69_1 : List Nat := []
private theorem filt_69_1 : allFilteredInRange 15030 1024 minList_69_1 = true := by decide +kernel
private theorem sub_ok_69_1 : RangeOK 160 15030 1024 :=
  rangeOK_of_filtered 15030 1024 minList_69_1 filt_69_1 (forall_mem_nil)

private def minList_69_2 : List Nat := []
private theorem filt_69_2 : allFilteredInRange 16054 1024 minList_69_2 = true := by decide +kernel
private theorem sub_ok_69_2 : RangeOK 160 16054 1024 :=
  rangeOK_of_filtered 16054 1024 minList_69_2 filt_69_2 (forall_mem_nil)

private def minList_69_3 : List Nat := []
private theorem filt_69_3 : allFilteredInRange 17078 1024 minList_69_3 = true := by decide +kernel
private theorem sub_ok_69_3 : RangeOK 160 17078 1024 :=
  rangeOK_of_filtered 17078 1024 minList_69_3 filt_69_3 (forall_mem_nil)

private def minList_69_4 : List Nat := [18724, 18725, 18726, 18729, 18730, 18731, 18732, 18733, 18738, 18739, 18740, 18741, 18742, 18761, 18762, 18763, 18764, 18765, 18770, 18771, 18772, 18773, 18774, 18777, 18778, 18779, 18788, 18789, 18790, 18793, 18794, 18795, 18796, 18797, 18834, 18835, 18836, 18837, 18838, 18841, 18842, 18843, 18852, 18853, 18854, 18857, 18858, 18859, 18860, 18861, 18866, 18867, 18868, 18869, 18870, 19018, 19019, 19020, 19021, 19026, 19027, 19028, 19029, 19030, 19033, 19034, 19035, 19044, 19045, 19046, 19049, 19050, 19051, 19052, 19053, 19090, 19091, 19092, 19093, 19094, 19097, 19098, 19099]
private theorem filt_69_4 : allFilteredInRange 18102 1006 minList_69_4 = true := by decide +kernel
private theorem sub_ok_69_4 : RangeOK 160 18102 1006 :=
  rangeOK_of_filtered 18102 1006 minList_69_4 filt_69_4 (forall_mem_cons c_69_31 (forall_mem_cons c_69_32 (forall_mem_cons c_69_33 (forall_mem_cons c_69_34 (forall_mem_cons c_69_35 (forall_mem_cons c_69_36 (forall_mem_cons c_69_37 (forall_mem_cons c_69_38 (forall_mem_cons c_69_39 (forall_mem_cons c_69_40 (forall_mem_cons c_69_41 (forall_mem_cons c_69_42 (forall_mem_cons c_69_43 (forall_mem_cons c_69_44 (forall_mem_cons c_69_45 (forall_mem_cons c_69_46 (forall_mem_cons c_69_47 (forall_mem_cons c_69_48 (forall_mem_cons c_69_49 (forall_mem_cons c_69_50 (forall_mem_cons c_69_51 (forall_mem_cons c_69_52 (forall_mem_cons c_69_53 (forall_mem_cons c_69_54 (forall_mem_cons c_69_55 (forall_mem_cons c_69_56 (forall_mem_cons c_69_57 (forall_mem_cons c_69_58 (forall_mem_cons c_69_59 (forall_mem_cons c_69_60 (forall_mem_cons c_69_61 (forall_mem_cons c_69_62 (forall_mem_cons c_69_63 (forall_mem_cons c_69_64 (forall_mem_cons c_69_65 (forall_mem_cons c_69_66 (forall_mem_cons c_69_67 (forall_mem_cons c_69_68 (forall_mem_cons c_69_69 (forall_mem_cons c_69_70 (forall_mem_cons c_69_71 (forall_mem_cons c_69_72 (forall_mem_cons c_69_73 (forall_mem_cons c_69_74 (forall_mem_cons c_69_75 (forall_mem_cons c_69_76 (forall_mem_cons c_69_77 (forall_mem_cons c_69_78 (forall_mem_cons c_69_79 (forall_mem_cons c_69_80 (forall_mem_cons c_69_81 (forall_mem_cons c_69_82 (forall_mem_cons c_69_83 (forall_mem_cons c_69_84 (forall_mem_cons c_69_85 (forall_mem_cons c_69_86 (forall_mem_cons c_69_87 (forall_mem_cons c_69_88 (forall_mem_cons c_69_89 (forall_mem_cons c_69_90 (forall_mem_cons c_69_91 (forall_mem_cons c_69_92 (forall_mem_cons c_69_93 (forall_mem_cons c_69_94 (forall_mem_cons c_69_95 (forall_mem_cons c_69_96 (forall_mem_cons c_69_97 (forall_mem_cons c_69_98 (forall_mem_cons c_69_99 (forall_mem_cons c_69_100 (forall_mem_cons c_69_101 (forall_mem_cons c_69_102 (forall_mem_cons c_69_103 (forall_mem_cons c_69_104 (forall_mem_cons c_69_105 (forall_mem_cons c_69_106 (forall_mem_cons c_69_107 (forall_mem_cons c_69_108 (forall_mem_cons c_69_109 (forall_mem_cons c_69_110 (forall_mem_cons c_69_111 (forall_mem_cons c_69_112 (forall_mem_cons c_69_113 (forall_mem_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem acc_ok_69_0 : RangeOK 160 14006 1024 := sub_ok_69_0
private theorem acc_ok_69_1 : RangeOK 160 14006 2048 :=
  rangeOK_append (a := 1024) (b := 1024) acc_ok_69_0 sub_ok_69_1
private theorem acc_ok_69_2 : RangeOK 160 14006 3072 :=
  rangeOK_append (a := 2048) (b := 1024) acc_ok_69_1 sub_ok_69_2
private theorem acc_ok_69_3 : RangeOK 160 14006 4096 :=
  rangeOK_append (a := 3072) (b := 1024) acc_ok_69_2 sub_ok_69_3
private theorem acc_ok_69_4 : RangeOK 160 14006 5102 :=
  rangeOK_append (a := 4096) (b := 1006) acc_ok_69_3 sub_ok_69_4

theorem range_ok_69 : RangeOK 160 14006 5102 := acc_ok_69_4

end Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5
