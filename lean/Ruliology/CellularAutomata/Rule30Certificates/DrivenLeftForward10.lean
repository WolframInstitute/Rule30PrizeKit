module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check1
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check2
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check3
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check4
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check5
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check6
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check7
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check8
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check9
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check10
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check11
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check12
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check13
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check14
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check15
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check16
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check17
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check18
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check19
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Check20

/-! Aggregated forward `bCap = 110` (`t = 89..142`) trace certificate. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem checkFwd10Group_of_lt {idx : Nat} (h : idx < numFwd10Groups) : checkFwd10Group idx = true := by
  have hlim : numFwd10Groups = 145387 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) fwd10_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) fwd10_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) fwd10_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) fwd10_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) fwd10_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) fwd10_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) fwd10_chunk_6 h6
  else if h7 : idx < 8192 then exact allRange_at (by omega) fwd10_chunk_7 h7
  else if h8 : idx < 9216 then exact allRange_at (by omega) fwd10_chunk_8 h8
  else if h9 : idx < 10240 then exact allRange_at (by omega) fwd10_chunk_9 h9
  else if h10 : idx < 11264 then exact allRange_at (by omega) fwd10_chunk_10 h10
  else if h11 : idx < 12288 then exact allRange_at (by omega) fwd10_chunk_11 h11
  else if h12 : idx < 13312 then exact allRange_at (by omega) fwd10_chunk_12 h12
  else if h13 : idx < 14336 then exact allRange_at (by omega) fwd10_chunk_13 h13
  else if h14 : idx < 15360 then exact allRange_at (by omega) fwd10_chunk_14 h14
  else if h15 : idx < 16384 then exact allRange_at (by omega) fwd10_chunk_15 h15
  else if h16 : idx < 17408 then exact allRange_at (by omega) fwd10_chunk_16 h16
  else if h17 : idx < 18432 then exact allRange_at (by omega) fwd10_chunk_17 h17
  else if h18 : idx < 19456 then exact allRange_at (by omega) fwd10_chunk_18 h18
  else if h19 : idx < 20480 then exact allRange_at (by omega) fwd10_chunk_19 h19
  else if h20 : idx < 21504 then exact allRange_at (by omega) fwd10_chunk_20 h20
  else if h21 : idx < 22528 then exact allRange_at (by omega) fwd10_chunk_21 h21
  else if h22 : idx < 23552 then exact allRange_at (by omega) fwd10_chunk_22 h22
  else if h23 : idx < 24576 then exact allRange_at (by omega) fwd10_chunk_23 h23
  else if h24 : idx < 25600 then exact allRange_at (by omega) fwd10_chunk_24 h24
  else if h25 : idx < 26624 then exact allRange_at (by omega) fwd10_chunk_25 h25
  else if h26 : idx < 27648 then exact allRange_at (by omega) fwd10_chunk_26 h26
  else if h27 : idx < 28672 then exact allRange_at (by omega) fwd10_chunk_27 h27
  else if h28 : idx < 29696 then exact allRange_at (by omega) fwd10_chunk_28 h28
  else if h29 : idx < 30720 then exact allRange_at (by omega) fwd10_chunk_29 h29
  else if h30 : idx < 31744 then exact allRange_at (by omega) fwd10_chunk_30 h30
  else if h31 : idx < 32768 then exact allRange_at (by omega) fwd10_chunk_31 h31
  else if h32 : idx < 33792 then exact allRange_at (by omega) fwd10_chunk_32 h32
  else if h33 : idx < 34816 then exact allRange_at (by omega) fwd10_chunk_33 h33
  else if h34 : idx < 35840 then exact allRange_at (by omega) fwd10_chunk_34 h34
  else if h35 : idx < 36864 then exact allRange_at (by omega) fwd10_chunk_35 h35
  else if h36 : idx < 37888 then exact allRange_at (by omega) fwd10_chunk_36 h36
  else if h37 : idx < 38912 then exact allRange_at (by omega) fwd10_chunk_37 h37
  else if h38 : idx < 39936 then exact allRange_at (by omega) fwd10_chunk_38 h38
  else if h39 : idx < 40960 then exact allRange_at (by omega) fwd10_chunk_39 h39
  else if h40 : idx < 41984 then exact allRange_at (by omega) fwd10_chunk_40 h40
  else if h41 : idx < 43008 then exact allRange_at (by omega) fwd10_chunk_41 h41
  else if h42 : idx < 44032 then exact allRange_at (by omega) fwd10_chunk_42 h42
  else if h43 : idx < 45056 then exact allRange_at (by omega) fwd10_chunk_43 h43
  else if h44 : idx < 46080 then exact allRange_at (by omega) fwd10_chunk_44 h44
  else if h45 : idx < 47104 then exact allRange_at (by omega) fwd10_chunk_45 h45
  else if h46 : idx < 48128 then exact allRange_at (by omega) fwd10_chunk_46 h46
  else if h47 : idx < 49152 then exact allRange_at (by omega) fwd10_chunk_47 h47
  else if h48 : idx < 50176 then exact allRange_at (by omega) fwd10_chunk_48 h48
  else if h49 : idx < 51200 then exact allRange_at (by omega) fwd10_chunk_49 h49
  else if h50 : idx < 52224 then exact allRange_at (by omega) fwd10_chunk_50 h50
  else if h51 : idx < 53248 then exact allRange_at (by omega) fwd10_chunk_51 h51
  else if h52 : idx < 54272 then exact allRange_at (by omega) fwd10_chunk_52 h52
  else if h53 : idx < 55296 then exact allRange_at (by omega) fwd10_chunk_53 h53
  else if h54 : idx < 56320 then exact allRange_at (by omega) fwd10_chunk_54 h54
  else if h55 : idx < 57344 then exact allRange_at (by omega) fwd10_chunk_55 h55
  else if h56 : idx < 58368 then exact allRange_at (by omega) fwd10_chunk_56 h56
  else if h57 : idx < 59392 then exact allRange_at (by omega) fwd10_chunk_57 h57
  else if h58 : idx < 60416 then exact allRange_at (by omega) fwd10_chunk_58 h58
  else if h59 : idx < 61440 then exact allRange_at (by omega) fwd10_chunk_59 h59
  else if h60 : idx < 62464 then exact allRange_at (by omega) fwd10_chunk_60 h60
  else if h61 : idx < 63488 then exact allRange_at (by omega) fwd10_chunk_61 h61
  else if h62 : idx < 64512 then exact allRange_at (by omega) fwd10_chunk_62 h62
  else if h63 : idx < 65536 then exact allRange_at (by omega) fwd10_chunk_63 h63
  else if h64 : idx < 66560 then exact allRange_at (by omega) fwd10_chunk_64 h64
  else if h65 : idx < 67584 then exact allRange_at (by omega) fwd10_chunk_65 h65
  else if h66 : idx < 68608 then exact allRange_at (by omega) fwd10_chunk_66 h66
  else if h67 : idx < 69632 then exact allRange_at (by omega) fwd10_chunk_67 h67
  else if h68 : idx < 70656 then exact allRange_at (by omega) fwd10_chunk_68 h68
  else if h69 : idx < 71680 then exact allRange_at (by omega) fwd10_chunk_69 h69
  else if h70 : idx < 72704 then exact allRange_at (by omega) fwd10_chunk_70 h70
  else if h71 : idx < 73728 then exact allRange_at (by omega) fwd10_chunk_71 h71
  else if h72 : idx < 74752 then exact allRange_at (by omega) fwd10_chunk_72 h72
  else if h73 : idx < 75776 then exact allRange_at (by omega) fwd10_chunk_73 h73
  else if h74 : idx < 76800 then exact allRange_at (by omega) fwd10_chunk_74 h74
  else if h75 : idx < 77824 then exact allRange_at (by omega) fwd10_chunk_75 h75
  else if h76 : idx < 78848 then exact allRange_at (by omega) fwd10_chunk_76 h76
  else if h77 : idx < 79872 then exact allRange_at (by omega) fwd10_chunk_77 h77
  else if h78 : idx < 80896 then exact allRange_at (by omega) fwd10_chunk_78 h78
  else if h79 : idx < 81920 then exact allRange_at (by omega) fwd10_chunk_79 h79
  else if h80 : idx < 82944 then exact allRange_at (by omega) fwd10_chunk_80 h80
  else if h81 : idx < 83968 then exact allRange_at (by omega) fwd10_chunk_81 h81
  else if h82 : idx < 84992 then exact allRange_at (by omega) fwd10_chunk_82 h82
  else if h83 : idx < 86016 then exact allRange_at (by omega) fwd10_chunk_83 h83
  else if h84 : idx < 87040 then exact allRange_at (by omega) fwd10_chunk_84 h84
  else if h85 : idx < 88064 then exact allRange_at (by omega) fwd10_chunk_85 h85
  else if h86 : idx < 89088 then exact allRange_at (by omega) fwd10_chunk_86 h86
  else if h87 : idx < 90112 then exact allRange_at (by omega) fwd10_chunk_87 h87
  else if h88 : idx < 91136 then exact allRange_at (by omega) fwd10_chunk_88 h88
  else if h89 : idx < 92160 then exact allRange_at (by omega) fwd10_chunk_89 h89
  else if h90 : idx < 93184 then exact allRange_at (by omega) fwd10_chunk_90 h90
  else if h91 : idx < 94208 then exact allRange_at (by omega) fwd10_chunk_91 h91
  else if h92 : idx < 95232 then exact allRange_at (by omega) fwd10_chunk_92 h92
  else if h93 : idx < 96256 then exact allRange_at (by omega) fwd10_chunk_93 h93
  else if h94 : idx < 97280 then exact allRange_at (by omega) fwd10_chunk_94 h94
  else if h95 : idx < 98304 then exact allRange_at (by omega) fwd10_chunk_95 h95
  else if h96 : idx < 99328 then exact allRange_at (by omega) fwd10_chunk_96 h96
  else if h97 : idx < 100352 then exact allRange_at (by omega) fwd10_chunk_97 h97
  else if h98 : idx < 101376 then exact allRange_at (by omega) fwd10_chunk_98 h98
  else if h99 : idx < 102400 then exact allRange_at (by omega) fwd10_chunk_99 h99
  else if h100 : idx < 103424 then exact allRange_at (by omega) fwd10_chunk_100 h100
  else if h101 : idx < 104448 then exact allRange_at (by omega) fwd10_chunk_101 h101
  else if h102 : idx < 105472 then exact allRange_at (by omega) fwd10_chunk_102 h102
  else if h103 : idx < 106496 then exact allRange_at (by omega) fwd10_chunk_103 h103
  else if h104 : idx < 107520 then exact allRange_at (by omega) fwd10_chunk_104 h104
  else if h105 : idx < 108544 then exact allRange_at (by omega) fwd10_chunk_105 h105
  else if h106 : idx < 109568 then exact allRange_at (by omega) fwd10_chunk_106 h106
  else if h107 : idx < 110592 then exact allRange_at (by omega) fwd10_chunk_107 h107
  else if h108 : idx < 111616 then exact allRange_at (by omega) fwd10_chunk_108 h108
  else if h109 : idx < 112640 then exact allRange_at (by omega) fwd10_chunk_109 h109
  else if h110 : idx < 113664 then exact allRange_at (by omega) fwd10_chunk_110 h110
  else if h111 : idx < 114688 then exact allRange_at (by omega) fwd10_chunk_111 h111
  else if h112 : idx < 115712 then exact allRange_at (by omega) fwd10_chunk_112 h112
  else if h113 : idx < 116736 then exact allRange_at (by omega) fwd10_chunk_113 h113
  else if h114 : idx < 117760 then exact allRange_at (by omega) fwd10_chunk_114 h114
  else if h115 : idx < 118784 then exact allRange_at (by omega) fwd10_chunk_115 h115
  else if h116 : idx < 119808 then exact allRange_at (by omega) fwd10_chunk_116 h116
  else if h117 : idx < 120832 then exact allRange_at (by omega) fwd10_chunk_117 h117
  else if h118 : idx < 121856 then exact allRange_at (by omega) fwd10_chunk_118 h118
  else if h119 : idx < 122880 then exact allRange_at (by omega) fwd10_chunk_119 h119
  else if h120 : idx < 123904 then exact allRange_at (by omega) fwd10_chunk_120 h120
  else if h121 : idx < 124928 then exact allRange_at (by omega) fwd10_chunk_121 h121
  else if h122 : idx < 125952 then exact allRange_at (by omega) fwd10_chunk_122 h122
  else if h123 : idx < 126976 then exact allRange_at (by omega) fwd10_chunk_123 h123
  else if h124 : idx < 128000 then exact allRange_at (by omega) fwd10_chunk_124 h124
  else if h125 : idx < 129024 then exact allRange_at (by omega) fwd10_chunk_125 h125
  else if h126 : idx < 130048 then exact allRange_at (by omega) fwd10_chunk_126 h126
  else if h127 : idx < 131072 then exact allRange_at (by omega) fwd10_chunk_127 h127
  else if h128 : idx < 132096 then exact allRange_at (by omega) fwd10_chunk_128 h128
  else if h129 : idx < 133120 then exact allRange_at (by omega) fwd10_chunk_129 h129
  else if h130 : idx < 134144 then exact allRange_at (by omega) fwd10_chunk_130 h130
  else if h131 : idx < 135168 then exact allRange_at (by omega) fwd10_chunk_131 h131
  else if h132 : idx < 136192 then exact allRange_at (by omega) fwd10_chunk_132 h132
  else if h133 : idx < 137216 then exact allRange_at (by omega) fwd10_chunk_133 h133
  else if h134 : idx < 138240 then exact allRange_at (by omega) fwd10_chunk_134 h134
  else if h135 : idx < 139264 then exact allRange_at (by omega) fwd10_chunk_135 h135
  else if h136 : idx < 140288 then exact allRange_at (by omega) fwd10_chunk_136 h136
  else if h137 : idx < 141312 then exact allRange_at (by omega) fwd10_chunk_137 h137
  else if h138 : idx < 142336 then exact allRange_at (by omega) fwd10_chunk_138 h138
  else if h139 : idx < 143360 then exact allRange_at (by omega) fwd10_chunk_139 h139
  else if h140 : idx < 144384 then exact allRange_at (by omega) fwd10_chunk_140 h140
  else if h141 : idx < 145387 then exact allRange_at (by omega) fwd10_chunk_141 h141
  else omega

theorem checkBase89_of_lt {j : Nat} (h : j < numBase89Groups) : checkBase89 j = true :=
  allBelow_at base89_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
