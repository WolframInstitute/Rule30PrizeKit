module

public import Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5Base

/-! Doubling-lane e = 5 (L = 64) kernel checks (part 18 of 72, range [2004, 2188), 115 prefixes). -/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

private theorem c_17_0 : checkPrefix17 2004 160 = true := by decide +kernel
private theorem c_17_1 : checkPrefix17 2005 160 = true := by decide +kernel
private theorem c_17_2 : checkPrefix17 2006 160 = true := by decide +kernel
private theorem c_17_3 : checkPrefix17 2007 160 = true := by decide +kernel
private theorem c_17_4 : checkPrefix17 2008 160 = true := by decide +kernel
private theorem c_17_5 : checkPrefix17 2009 160 = true := by decide +kernel
private theorem c_17_6 : checkPrefix17 2010 160 = true := by decide +kernel
private theorem c_17_7 : checkPrefix17 2011 160 = true := by decide +kernel
private theorem c_17_8 : checkPrefix17 2012 160 = true := by decide +kernel
private theorem c_17_9 : checkPrefix17 2013 160 = true := by decide +kernel
private theorem c_17_10 : checkPrefix17 2014 160 = true := by decide +kernel
private theorem c_17_11 : checkPrefix17 2015 160 = true := by decide +kernel
private theorem c_17_12 : checkPrefix17 2016 160 = true := by decide +kernel
private theorem c_17_13 : checkPrefix17 2080 160 = true := by decide +kernel
private theorem c_17_14 : checkPrefix17 2081 160 = true := by decide +kernel
private theorem c_17_15 : checkPrefix17 2082 160 = true := by decide +kernel
private theorem c_17_16 : checkPrefix17 2083 160 = true := by decide +kernel
private theorem c_17_17 : checkPrefix17 2084 160 = true := by decide +kernel
private theorem c_17_18 : checkPrefix17 2085 160 = true := by decide +kernel
private theorem c_17_19 : checkPrefix17 2086 160 = true := by decide +kernel
private theorem c_17_20 : checkPrefix17 2087 160 = true := by decide +kernel
private theorem c_17_21 : checkPrefix17 2088 160 = true := by decide +kernel
private theorem c_17_22 : checkPrefix17 2089 160 = true := by decide +kernel
private theorem c_17_23 : checkPrefix17 2090 160 = true := by decide +kernel
private theorem c_17_24 : checkPrefix17 2091 160 = true := by decide +kernel
private theorem c_17_25 : checkPrefix17 2092 160 = true := by decide +kernel
private theorem c_17_26 : checkPrefix17 2093 160 = true := by decide +kernel
private theorem c_17_27 : checkPrefix17 2094 160 = true := by decide +kernel
private theorem c_17_28 : checkPrefix17 2095 160 = true := by decide +kernel
private theorem c_17_29 : checkPrefix17 2096 160 = true := by decide +kernel
private theorem c_17_30 : checkPrefix17 2097 160 = true := by decide +kernel
private theorem c_17_31 : checkPrefix17 2098 160 = true := by decide +kernel
private theorem c_17_32 : checkPrefix17 2099 160 = true := by decide +kernel
private theorem c_17_33 : checkPrefix17 2100 160 = true := by decide +kernel
private theorem c_17_34 : checkPrefix17 2101 160 = true := by decide +kernel
private theorem c_17_35 : checkPrefix17 2102 160 = true := by decide +kernel
private theorem c_17_36 : checkPrefix17 2103 160 = true := by decide +kernel
private theorem c_17_37 : checkPrefix17 2104 160 = true := by decide +kernel
private theorem c_17_38 : checkPrefix17 2105 160 = true := by decide +kernel
private theorem c_17_39 : checkPrefix17 2106 160 = true := by decide +kernel
private theorem c_17_40 : checkPrefix17 2107 160 = true := by decide +kernel
private theorem c_17_41 : checkPrefix17 2108 160 = true := by decide +kernel
private theorem c_17_42 : checkPrefix17 2109 160 = true := by decide +kernel
private theorem c_17_43 : checkPrefix17 2110 160 = true := by decide +kernel
private theorem c_17_44 : checkPrefix17 2113 160 = true := by decide +kernel
private theorem c_17_45 : checkPrefix17 2114 160 = true := by decide +kernel
private theorem c_17_46 : checkPrefix17 2115 160 = true := by decide +kernel
private theorem c_17_47 : checkPrefix17 2116 160 = true := by decide +kernel
private theorem c_17_48 : checkPrefix17 2117 160 = true := by decide +kernel
private theorem c_17_49 : checkPrefix17 2118 160 = true := by decide +kernel
private theorem c_17_50 : checkPrefix17 2119 160 = true := by decide +kernel
private theorem c_17_51 : checkPrefix17 2120 160 = true := by decide +kernel
private theorem c_17_52 : checkPrefix17 2121 160 = true := by decide +kernel
private theorem c_17_53 : checkPrefix17 2122 160 = true := by decide +kernel
private theorem c_17_54 : checkPrefix17 2123 160 = true := by decide +kernel
private theorem c_17_55 : checkPrefix17 2124 160 = true := by decide +kernel
private theorem c_17_56 : checkPrefix17 2125 160 = true := by decide +kernel
private theorem c_17_57 : checkPrefix17 2126 160 = true := by decide +kernel
private theorem c_17_58 : checkPrefix17 2127 160 = true := by decide +kernel
private theorem c_17_59 : checkPrefix17 2128 160 = true := by decide +kernel
private theorem c_17_60 : checkPrefix17 2129 160 = true := by decide +kernel
private theorem c_17_61 : checkPrefix17 2130 160 = true := by decide +kernel
private theorem c_17_62 : checkPrefix17 2131 160 = true := by decide +kernel
private theorem c_17_63 : checkPrefix17 2132 160 = true := by decide +kernel
private theorem c_17_64 : checkPrefix17 2133 160 = true := by decide +kernel
private theorem c_17_65 : checkPrefix17 2134 160 = true := by decide +kernel
private theorem c_17_66 : checkPrefix17 2135 160 = true := by decide +kernel
private theorem c_17_67 : checkPrefix17 2136 160 = true := by decide +kernel
private theorem c_17_68 : checkPrefix17 2137 160 = true := by decide +kernel
private theorem c_17_69 : checkPrefix17 2138 160 = true := by decide +kernel
private theorem c_17_70 : checkPrefix17 2139 160 = true := by decide +kernel
private theorem c_17_71 : checkPrefix17 2140 160 = true := by decide +kernel
private theorem c_17_72 : checkPrefix17 2141 160 = true := by decide +kernel
private theorem c_17_73 : checkPrefix17 2142 160 = true := by decide +kernel
private theorem c_17_74 : checkPrefix17 2143 160 = true := by decide +kernel
private theorem c_17_75 : checkPrefix17 2144 160 = true := by decide +kernel
private theorem c_17_76 : checkPrefix17 2145 160 = true := by decide +kernel
private theorem c_17_77 : checkPrefix17 2146 160 = true := by decide +kernel
private theorem c_17_78 : checkPrefix17 2147 160 = true := by decide +kernel
private theorem c_17_79 : checkPrefix17 2148 160 = true := by decide +kernel
private theorem c_17_80 : checkPrefix17 2149 160 = true := by decide +kernel
private theorem c_17_81 : checkPrefix17 2150 160 = true := by decide +kernel
private theorem c_17_82 : checkPrefix17 2151 160 = true := by decide +kernel
private theorem c_17_83 : checkPrefix17 2152 160 = true := by decide +kernel
private theorem c_17_84 : checkPrefix17 2153 160 = true := by decide +kernel
private theorem c_17_85 : checkPrefix17 2154 160 = true := by decide +kernel
private theorem c_17_86 : checkPrefix17 2155 160 = true := by decide +kernel
private theorem c_17_87 : checkPrefix17 2156 160 = true := by decide +kernel
private theorem c_17_88 : checkPrefix17 2157 160 = true := by decide +kernel
private theorem c_17_89 : checkPrefix17 2158 160 = true := by decide +kernel
private theorem c_17_90 : checkPrefix17 2159 160 = true := by decide +kernel
private theorem c_17_91 : checkPrefix17 2160 160 = true := by decide +kernel
private theorem c_17_92 : checkPrefix17 2161 160 = true := by decide +kernel
private theorem c_17_93 : checkPrefix17 2162 160 = true := by decide +kernel
private theorem c_17_94 : checkPrefix17 2163 160 = true := by decide +kernel
private theorem c_17_95 : checkPrefix17 2164 160 = true := by decide +kernel
private theorem c_17_96 : checkPrefix17 2165 160 = true := by decide +kernel
private theorem c_17_97 : checkPrefix17 2166 160 = true := by decide +kernel
private theorem c_17_98 : checkPrefix17 2167 160 = true := by decide +kernel
private theorem c_17_99 : checkPrefix17 2168 160 = true := by decide +kernel
private theorem c_17_100 : checkPrefix17 2169 160 = true := by decide +kernel
private theorem c_17_101 : checkPrefix17 2170 160 = true := by decide +kernel
private theorem c_17_102 : checkPrefix17 2171 160 = true := by decide +kernel
private theorem c_17_103 : checkPrefix17 2172 160 = true := by decide +kernel
private theorem c_17_104 : checkPrefix17 2173 160 = true := by decide +kernel
private theorem c_17_105 : checkPrefix17 2178 160 = true := by decide +kernel
private theorem c_17_106 : checkPrefix17 2179 160 = true := by decide +kernel
private theorem c_17_107 : checkPrefix17 2180 160 = true := by decide +kernel
private theorem c_17_108 : checkPrefix17 2181 160 = true := by decide +kernel
private theorem c_17_109 : checkPrefix17 2182 160 = true := by decide +kernel
private theorem c_17_110 : checkPrefix17 2183 160 = true := by decide +kernel
private theorem c_17_111 : checkPrefix17 2184 160 = true := by decide +kernel
private theorem c_17_112 : checkPrefix17 2185 160 = true := by decide +kernel
private theorem c_17_113 : checkPrefix17 2186 160 = true := by decide +kernel
private theorem c_17_114 : checkPrefix17 2187 160 = true := by decide +kernel

private def minList_17_0 : List Nat := [2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106, 2107, 2108, 2109, 2110, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 2126, 2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2187]
private theorem filt_17_0 : allFilteredInRange 2004 184 minList_17_0 = true := by decide +kernel
private theorem sub_ok_17_0 : RangeOK 160 2004 184 :=
  rangeOK_of_filtered 2004 184 minList_17_0 filt_17_0 (forall_mem_cons c_17_0 (forall_mem_cons c_17_1 (forall_mem_cons c_17_2 (forall_mem_cons c_17_3 (forall_mem_cons c_17_4 (forall_mem_cons c_17_5 (forall_mem_cons c_17_6 (forall_mem_cons c_17_7 (forall_mem_cons c_17_8 (forall_mem_cons c_17_9 (forall_mem_cons c_17_10 (forall_mem_cons c_17_11 (forall_mem_cons c_17_12 (forall_mem_cons c_17_13 (forall_mem_cons c_17_14 (forall_mem_cons c_17_15 (forall_mem_cons c_17_16 (forall_mem_cons c_17_17 (forall_mem_cons c_17_18 (forall_mem_cons c_17_19 (forall_mem_cons c_17_20 (forall_mem_cons c_17_21 (forall_mem_cons c_17_22 (forall_mem_cons c_17_23 (forall_mem_cons c_17_24 (forall_mem_cons c_17_25 (forall_mem_cons c_17_26 (forall_mem_cons c_17_27 (forall_mem_cons c_17_28 (forall_mem_cons c_17_29 (forall_mem_cons c_17_30 (forall_mem_cons c_17_31 (forall_mem_cons c_17_32 (forall_mem_cons c_17_33 (forall_mem_cons c_17_34 (forall_mem_cons c_17_35 (forall_mem_cons c_17_36 (forall_mem_cons c_17_37 (forall_mem_cons c_17_38 (forall_mem_cons c_17_39 (forall_mem_cons c_17_40 (forall_mem_cons c_17_41 (forall_mem_cons c_17_42 (forall_mem_cons c_17_43 (forall_mem_cons c_17_44 (forall_mem_cons c_17_45 (forall_mem_cons c_17_46 (forall_mem_cons c_17_47 (forall_mem_cons c_17_48 (forall_mem_cons c_17_49 (forall_mem_cons c_17_50 (forall_mem_cons c_17_51 (forall_mem_cons c_17_52 (forall_mem_cons c_17_53 (forall_mem_cons c_17_54 (forall_mem_cons c_17_55 (forall_mem_cons c_17_56 (forall_mem_cons c_17_57 (forall_mem_cons c_17_58 (forall_mem_cons c_17_59 (forall_mem_cons c_17_60 (forall_mem_cons c_17_61 (forall_mem_cons c_17_62 (forall_mem_cons c_17_63 (forall_mem_cons c_17_64 (forall_mem_cons c_17_65 (forall_mem_cons c_17_66 (forall_mem_cons c_17_67 (forall_mem_cons c_17_68 (forall_mem_cons c_17_69 (forall_mem_cons c_17_70 (forall_mem_cons c_17_71 (forall_mem_cons c_17_72 (forall_mem_cons c_17_73 (forall_mem_cons c_17_74 (forall_mem_cons c_17_75 (forall_mem_cons c_17_76 (forall_mem_cons c_17_77 (forall_mem_cons c_17_78 (forall_mem_cons c_17_79 (forall_mem_cons c_17_80 (forall_mem_cons c_17_81 (forall_mem_cons c_17_82 (forall_mem_cons c_17_83 (forall_mem_cons c_17_84 (forall_mem_cons c_17_85 (forall_mem_cons c_17_86 (forall_mem_cons c_17_87 (forall_mem_cons c_17_88 (forall_mem_cons c_17_89 (forall_mem_cons c_17_90 (forall_mem_cons c_17_91 (forall_mem_cons c_17_92 (forall_mem_cons c_17_93 (forall_mem_cons c_17_94 (forall_mem_cons c_17_95 (forall_mem_cons c_17_96 (forall_mem_cons c_17_97 (forall_mem_cons c_17_98 (forall_mem_cons c_17_99 (forall_mem_cons c_17_100 (forall_mem_cons c_17_101 (forall_mem_cons c_17_102 (forall_mem_cons c_17_103 (forall_mem_cons c_17_104 (forall_mem_cons c_17_105 (forall_mem_cons c_17_106 (forall_mem_cons c_17_107 (forall_mem_cons c_17_108 (forall_mem_cons c_17_109 (forall_mem_cons c_17_110 (forall_mem_cons c_17_111 (forall_mem_cons c_17_112 (forall_mem_cons c_17_113 (forall_mem_cons c_17_114 (forall_mem_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem range_ok_17 : RangeOK 160 2004 184 := sub_ok_17_0

end Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5
