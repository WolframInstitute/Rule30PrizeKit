module

public import Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5Base

/-! Doubling-lane e = 5 (L = 64) kernel checks (part 1 of 72, range [0, 115), 115 prefixes). -/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

private theorem c_0_0 : checkPrefix17 0 160 = true := by decide +kernel
private theorem c_0_1 : checkPrefix17 1 160 = true := by decide +kernel
private theorem c_0_2 : checkPrefix17 2 160 = true := by decide +kernel
private theorem c_0_3 : checkPrefix17 3 160 = true := by decide +kernel
private theorem c_0_4 : checkPrefix17 4 160 = true := by decide +kernel
private theorem c_0_5 : checkPrefix17 5 160 = true := by decide +kernel
private theorem c_0_6 : checkPrefix17 6 160 = true := by decide +kernel
private theorem c_0_7 : checkPrefix17 7 160 = true := by decide +kernel
private theorem c_0_8 : checkPrefix17 8 160 = true := by decide +kernel
private theorem c_0_9 : checkPrefix17 9 160 = true := by decide +kernel
private theorem c_0_10 : checkPrefix17 10 160 = true := by decide +kernel
private theorem c_0_11 : checkPrefix17 11 160 = true := by decide +kernel
private theorem c_0_12 : checkPrefix17 12 160 = true := by decide +kernel
private theorem c_0_13 : checkPrefix17 13 160 = true := by decide +kernel
private theorem c_0_14 : checkPrefix17 14 160 = true := by decide +kernel
private theorem c_0_15 : checkPrefix17 15 160 = true := by decide +kernel
private theorem c_0_16 : checkPrefix17 16 160 = true := by decide +kernel
private theorem c_0_17 : checkPrefix17 17 160 = true := by decide +kernel
private theorem c_0_18 : checkPrefix17 18 160 = true := by decide +kernel
private theorem c_0_19 : checkPrefix17 19 160 = true := by decide +kernel
private theorem c_0_20 : checkPrefix17 20 160 = true := by decide +kernel
private theorem c_0_21 : checkPrefix17 21 160 = true := by decide +kernel
private theorem c_0_22 : checkPrefix17 22 160 = true := by decide +kernel
private theorem c_0_23 : checkPrefix17 23 160 = true := by decide +kernel
private theorem c_0_24 : checkPrefix17 24 160 = true := by decide +kernel
private theorem c_0_25 : checkPrefix17 25 160 = true := by decide +kernel
private theorem c_0_26 : checkPrefix17 26 160 = true := by decide +kernel
private theorem c_0_27 : checkPrefix17 27 160 = true := by decide +kernel
private theorem c_0_28 : checkPrefix17 28 160 = true := by decide +kernel
private theorem c_0_29 : checkPrefix17 29 160 = true := by decide +kernel
private theorem c_0_30 : checkPrefix17 30 160 = true := by decide +kernel
private theorem c_0_31 : checkPrefix17 31 160 = true := by decide +kernel
private theorem c_0_32 : checkPrefix17 32 160 = true := by decide +kernel
private theorem c_0_33 : checkPrefix17 33 160 = true := by decide +kernel
private theorem c_0_34 : checkPrefix17 34 160 = true := by decide +kernel
private theorem c_0_35 : checkPrefix17 35 160 = true := by decide +kernel
private theorem c_0_36 : checkPrefix17 36 160 = true := by decide +kernel
private theorem c_0_37 : checkPrefix17 37 160 = true := by decide +kernel
private theorem c_0_38 : checkPrefix17 38 160 = true := by decide +kernel
private theorem c_0_39 : checkPrefix17 39 160 = true := by decide +kernel
private theorem c_0_40 : checkPrefix17 40 160 = true := by decide +kernel
private theorem c_0_41 : checkPrefix17 41 160 = true := by decide +kernel
private theorem c_0_42 : checkPrefix17 42 160 = true := by decide +kernel
private theorem c_0_43 : checkPrefix17 43 160 = true := by decide +kernel
private theorem c_0_44 : checkPrefix17 44 160 = true := by decide +kernel
private theorem c_0_45 : checkPrefix17 45 160 = true := by decide +kernel
private theorem c_0_46 : checkPrefix17 46 160 = true := by decide +kernel
private theorem c_0_47 : checkPrefix17 47 160 = true := by decide +kernel
private theorem c_0_48 : checkPrefix17 48 160 = true := by decide +kernel
private theorem c_0_49 : checkPrefix17 49 160 = true := by decide +kernel
private theorem c_0_50 : checkPrefix17 50 160 = true := by decide +kernel
private theorem c_0_51 : checkPrefix17 51 160 = true := by decide +kernel
private theorem c_0_52 : checkPrefix17 52 160 = true := by decide +kernel
private theorem c_0_53 : checkPrefix17 53 160 = true := by decide +kernel
private theorem c_0_54 : checkPrefix17 54 160 = true := by decide +kernel
private theorem c_0_55 : checkPrefix17 55 160 = true := by decide +kernel
private theorem c_0_56 : checkPrefix17 56 160 = true := by decide +kernel
private theorem c_0_57 : checkPrefix17 57 160 = true := by decide +kernel
private theorem c_0_58 : checkPrefix17 58 160 = true := by decide +kernel
private theorem c_0_59 : checkPrefix17 59 160 = true := by decide +kernel
private theorem c_0_60 : checkPrefix17 60 160 = true := by decide +kernel
private theorem c_0_61 : checkPrefix17 61 160 = true := by decide +kernel
private theorem c_0_62 : checkPrefix17 62 160 = true := by decide +kernel
private theorem c_0_63 : checkPrefix17 63 160 = true := by decide +kernel
private theorem c_0_64 : checkPrefix17 64 160 = true := by decide +kernel
private theorem c_0_65 : checkPrefix17 65 160 = true := by decide +kernel
private theorem c_0_66 : checkPrefix17 66 160 = true := by decide +kernel
private theorem c_0_67 : checkPrefix17 67 160 = true := by decide +kernel
private theorem c_0_68 : checkPrefix17 68 160 = true := by decide +kernel
private theorem c_0_69 : checkPrefix17 69 160 = true := by decide +kernel
private theorem c_0_70 : checkPrefix17 70 160 = true := by decide +kernel
private theorem c_0_71 : checkPrefix17 71 160 = true := by decide +kernel
private theorem c_0_72 : checkPrefix17 72 160 = true := by decide +kernel
private theorem c_0_73 : checkPrefix17 73 160 = true := by decide +kernel
private theorem c_0_74 : checkPrefix17 74 160 = true := by decide +kernel
private theorem c_0_75 : checkPrefix17 75 160 = true := by decide +kernel
private theorem c_0_76 : checkPrefix17 76 160 = true := by decide +kernel
private theorem c_0_77 : checkPrefix17 77 160 = true := by decide +kernel
private theorem c_0_78 : checkPrefix17 78 160 = true := by decide +kernel
private theorem c_0_79 : checkPrefix17 79 160 = true := by decide +kernel
private theorem c_0_80 : checkPrefix17 80 160 = true := by decide +kernel
private theorem c_0_81 : checkPrefix17 81 160 = true := by decide +kernel
private theorem c_0_82 : checkPrefix17 82 160 = true := by decide +kernel
private theorem c_0_83 : checkPrefix17 83 160 = true := by decide +kernel
private theorem c_0_84 : checkPrefix17 84 160 = true := by decide +kernel
private theorem c_0_85 : checkPrefix17 85 160 = true := by decide +kernel
private theorem c_0_86 : checkPrefix17 86 160 = true := by decide +kernel
private theorem c_0_87 : checkPrefix17 87 160 = true := by decide +kernel
private theorem c_0_88 : checkPrefix17 88 160 = true := by decide +kernel
private theorem c_0_89 : checkPrefix17 89 160 = true := by decide +kernel
private theorem c_0_90 : checkPrefix17 90 160 = true := by decide +kernel
private theorem c_0_91 : checkPrefix17 91 160 = true := by decide +kernel
private theorem c_0_92 : checkPrefix17 92 160 = true := by decide +kernel
private theorem c_0_93 : checkPrefix17 93 160 = true := by decide +kernel
private theorem c_0_94 : checkPrefix17 94 160 = true := by decide +kernel
private theorem c_0_95 : checkPrefix17 95 160 = true := by decide +kernel
private theorem c_0_96 : checkPrefix17 96 160 = true := by decide +kernel
private theorem c_0_97 : checkPrefix17 97 160 = true := by decide +kernel
private theorem c_0_98 : checkPrefix17 98 160 = true := by decide +kernel
private theorem c_0_99 : checkPrefix17 99 160 = true := by decide +kernel
private theorem c_0_100 : checkPrefix17 100 160 = true := by decide +kernel
private theorem c_0_101 : checkPrefix17 101 160 = true := by decide +kernel
private theorem c_0_102 : checkPrefix17 102 160 = true := by decide +kernel
private theorem c_0_103 : checkPrefix17 103 160 = true := by decide +kernel
private theorem c_0_104 : checkPrefix17 104 160 = true := by decide +kernel
private theorem c_0_105 : checkPrefix17 105 160 = true := by decide +kernel
private theorem c_0_106 : checkPrefix17 106 160 = true := by decide +kernel
private theorem c_0_107 : checkPrefix17 107 160 = true := by decide +kernel
private theorem c_0_108 : checkPrefix17 108 160 = true := by decide +kernel
private theorem c_0_109 : checkPrefix17 109 160 = true := by decide +kernel
private theorem c_0_110 : checkPrefix17 110 160 = true := by decide +kernel
private theorem c_0_111 : checkPrefix17 111 160 = true := by decide +kernel
private theorem c_0_112 : checkPrefix17 112 160 = true := by decide +kernel
private theorem c_0_113 : checkPrefix17 113 160 = true := by decide +kernel
private theorem c_0_114 : checkPrefix17 114 160 = true := by decide +kernel

private def minList_0_0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114]
private theorem filt_0_0 : allFilteredInRange 0 115 minList_0_0 = true := by decide +kernel
private theorem sub_ok_0_0 : RangeOK 160 0 115 :=
  rangeOK_of_filtered 0 115 minList_0_0 filt_0_0 (forall_mem_cons c_0_0 (forall_mem_cons c_0_1 (forall_mem_cons c_0_2 (forall_mem_cons c_0_3 (forall_mem_cons c_0_4 (forall_mem_cons c_0_5 (forall_mem_cons c_0_6 (forall_mem_cons c_0_7 (forall_mem_cons c_0_8 (forall_mem_cons c_0_9 (forall_mem_cons c_0_10 (forall_mem_cons c_0_11 (forall_mem_cons c_0_12 (forall_mem_cons c_0_13 (forall_mem_cons c_0_14 (forall_mem_cons c_0_15 (forall_mem_cons c_0_16 (forall_mem_cons c_0_17 (forall_mem_cons c_0_18 (forall_mem_cons c_0_19 (forall_mem_cons c_0_20 (forall_mem_cons c_0_21 (forall_mem_cons c_0_22 (forall_mem_cons c_0_23 (forall_mem_cons c_0_24 (forall_mem_cons c_0_25 (forall_mem_cons c_0_26 (forall_mem_cons c_0_27 (forall_mem_cons c_0_28 (forall_mem_cons c_0_29 (forall_mem_cons c_0_30 (forall_mem_cons c_0_31 (forall_mem_cons c_0_32 (forall_mem_cons c_0_33 (forall_mem_cons c_0_34 (forall_mem_cons c_0_35 (forall_mem_cons c_0_36 (forall_mem_cons c_0_37 (forall_mem_cons c_0_38 (forall_mem_cons c_0_39 (forall_mem_cons c_0_40 (forall_mem_cons c_0_41 (forall_mem_cons c_0_42 (forall_mem_cons c_0_43 (forall_mem_cons c_0_44 (forall_mem_cons c_0_45 (forall_mem_cons c_0_46 (forall_mem_cons c_0_47 (forall_mem_cons c_0_48 (forall_mem_cons c_0_49 (forall_mem_cons c_0_50 (forall_mem_cons c_0_51 (forall_mem_cons c_0_52 (forall_mem_cons c_0_53 (forall_mem_cons c_0_54 (forall_mem_cons c_0_55 (forall_mem_cons c_0_56 (forall_mem_cons c_0_57 (forall_mem_cons c_0_58 (forall_mem_cons c_0_59 (forall_mem_cons c_0_60 (forall_mem_cons c_0_61 (forall_mem_cons c_0_62 (forall_mem_cons c_0_63 (forall_mem_cons c_0_64 (forall_mem_cons c_0_65 (forall_mem_cons c_0_66 (forall_mem_cons c_0_67 (forall_mem_cons c_0_68 (forall_mem_cons c_0_69 (forall_mem_cons c_0_70 (forall_mem_cons c_0_71 (forall_mem_cons c_0_72 (forall_mem_cons c_0_73 (forall_mem_cons c_0_74 (forall_mem_cons c_0_75 (forall_mem_cons c_0_76 (forall_mem_cons c_0_77 (forall_mem_cons c_0_78 (forall_mem_cons c_0_79 (forall_mem_cons c_0_80 (forall_mem_cons c_0_81 (forall_mem_cons c_0_82 (forall_mem_cons c_0_83 (forall_mem_cons c_0_84 (forall_mem_cons c_0_85 (forall_mem_cons c_0_86 (forall_mem_cons c_0_87 (forall_mem_cons c_0_88 (forall_mem_cons c_0_89 (forall_mem_cons c_0_90 (forall_mem_cons c_0_91 (forall_mem_cons c_0_92 (forall_mem_cons c_0_93 (forall_mem_cons c_0_94 (forall_mem_cons c_0_95 (forall_mem_cons c_0_96 (forall_mem_cons c_0_97 (forall_mem_cons c_0_98 (forall_mem_cons c_0_99 (forall_mem_cons c_0_100 (forall_mem_cons c_0_101 (forall_mem_cons c_0_102 (forall_mem_cons c_0_103 (forall_mem_cons c_0_104 (forall_mem_cons c_0_105 (forall_mem_cons c_0_106 (forall_mem_cons c_0_107 (forall_mem_cons c_0_108 (forall_mem_cons c_0_109 (forall_mem_cons c_0_110 (forall_mem_cons c_0_111 (forall_mem_cons c_0_112 (forall_mem_cons c_0_113 (forall_mem_cons c_0_114 (forall_mem_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem range_ok_0 : RangeOK 160 0 115 := sub_ok_0_0

end Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5
