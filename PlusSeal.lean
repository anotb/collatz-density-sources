module
public import PlusMerge
public import PlusMin
public import PlusTip
public import PlusC000
public import PlusC001
public import PlusC002
public import PlusC003
public import PlusC004
public import PlusC005
public import PlusC006
public import PlusC007
public import PlusC008
public import PlusC010
public import PlusC011
public import PlusC012
public import PlusC013
public import PlusC014
public import PlusC015
public import PlusC016
public import PlusC017
public import PlusC018
public import PlusC020
public import PlusC021
public import PlusC022
public import PlusC023
public import PlusC024
public import PlusC025
public import PlusC026
public import PlusC027
public import PlusC028
public import PlusC030
public import PlusC031
public import PlusC032
public import PlusC033
public import PlusC034
public import PlusC035
public import PlusC036
public import PlusC037
public import PlusC038
public import PlusC040
public import PlusC041
public import PlusC042
public import PlusC043
public import PlusC044
public import PlusC045
public import PlusC046
public import PlusC047
public import PlusC048
public import PlusC050
public import PlusC051
public import PlusC052
public import PlusC053
public import PlusC054
public import PlusC055
public import PlusC056
public import PlusC057
public import PlusC058
public import PlusC060
public import PlusC061
public import PlusC062
public import PlusC063
public import PlusC064
public import PlusC065
public import PlusC066
public import PlusC067
public import PlusC068
public import PlusC070
public import PlusC071
public import PlusC072
public import PlusC073
public import PlusC074
public import PlusC075
public import PlusC076
public import PlusC077
public import PlusC078
public import PlusC080
public import PlusC081
public import PlusC082
public import PlusC083
public import PlusC084
public import PlusC085
public import PlusC086
public import PlusC087
public import PlusC088
public import PlusC090
public import PlusC091
public import PlusC092
public import PlusC093
public import PlusC094
public import PlusC095
public import PlusC096
public import PlusC097
public import PlusC098
public import PlusC100
public import PlusC101
public import PlusC102
public import PlusC103
public import PlusC104
public import PlusC105
public import PlusC106
public import PlusC107
public import PlusC108
public import PlusC110
public import PlusC111
public import PlusC112
public import PlusC113
public import PlusC114
public import PlusC115
public import PlusC116
public import PlusC117
public import PlusC118
public import PlusC120
public import PlusC121
public import PlusC122
public import PlusC123
public import PlusC124
public import PlusC125
public import PlusC126
public import PlusC127
public import PlusC128
public import PlusC130
public import PlusC131
public import PlusC132
public import PlusC133
public import PlusC134
public import PlusC135
public import PlusC136
public import PlusC137
public import PlusC138

/-! All 1,807,962,282 row inequalities and the same number of projection bounds. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Pack CollatzLocal.Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private noncomputable def fullRows (c : ℕ) : ℕ → ℕ :=
  (if c < 7 then (if c < 3 then (if c < 1 then full0 else (if c < 2 then full1 else full2)) else (if c < 5 then (if c < 4 then full3 else full4) else (if c < 6 then full5 else full6))) else (if c < 10 then (if c < 8 then full7 else (if c < 9 then full8 else full9)) else (if c < 12 then (if c < 11 then full10 else full11) else (if c < 13 then full12 else full13))))

private noncomputable def lowRows (c : ℕ) : ℕ → ℕ :=
  (if c < 7 then (if c < 3 then (if c < 1 then low0 else (if c < 2 then low1 else low2)) else (if c < 5 then (if c < 4 then low3 else low4) else (if c < 6 then low5 else low6))) else (if c < 10 then (if c < 8 then low7 else (if c < 9 then low8 else low9)) else (if c < 12 then (if c < 11 then low10 else low11) else (if c < 13 then low12 else low13))))

private theorem credit0 : ∀ h < 6561, test 6561 6561 13 77087841 0 0 full0 full2 low0 low0 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 0 0 full0 full2 low0 low0) ready0_0 ready0_1 ready0_2 ready0_3 ready0_4 ready0_5 ready0_6 ready0_7 ready0_8

private theorem credit1 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full1 full3 low1 low0 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full1 full3 low1 low0) ready1_0 ready1_1 ready1_2 ready1_3 ready1_4 ready1_5 ready1_6 ready1_7 ready1_8

private theorem credit2 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full2 full4 low2 low1 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full2 full4 low2 low1) ready2_0 ready2_1 ready2_2 ready2_3 ready2_4 ready2_5 ready2_6 ready2_7 ready2_8

private theorem credit3 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full3 full5 low3 low2 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full3 full5 low3 low2) ready3_0 ready3_1 ready3_2 ready3_3 ready3_4 ready3_5 ready3_6 ready3_7 ready3_8

private theorem credit4 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full4 full6 low4 low3 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full4 full6 low4 low3) ready4_0 ready4_1 ready4_2 ready4_3 ready4_4 ready4_5 ready4_6 ready4_7 ready4_8

private theorem credit5 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full5 full7 low5 low4 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full5 full7 low5 low4) ready5_0 ready5_1 ready5_2 ready5_3 ready5_4 ready5_5 ready5_6 ready5_7 ready5_8

private theorem credit6 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full6 full8 low6 low5 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full6 full8 low6 low5) ready6_0 ready6_1 ready6_2 ready6_3 ready6_4 ready6_5 ready6_6 ready6_7 ready6_8

private theorem credit7 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full7 full9 low7 low6 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full7 full9 low7 low6) ready7_0 ready7_1 ready7_2 ready7_3 ready7_4 ready7_5 ready7_6 ready7_7 ready7_8

private theorem credit8 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full8 full10 low8 low7 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full8 full10 low8 low7) ready8_0 ready8_1 ready8_2 ready8_3 ready8_4 ready8_5 ready8_6 ready8_7 ready8_8

private theorem credit9 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full9 full11 low9 low8 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full9 full11 low9 low8) ready9_0 ready9_1 ready9_2 ready9_3 ready9_4 ready9_5 ready9_6 ready9_7 ready9_8

private theorem credit10 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full10 full12 low10 low9 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full10 full12 low10 low9) ready10_0 ready10_1 ready10_2 ready10_3 ready10_4 ready10_5 ready10_6 ready10_7 ready10_8

private theorem credit11 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full11 full13 low11 low10 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full11 full13 low11 low10) ready11_0 ready11_1 ready11_2 ready11_3 ready11_4 ready11_5 ready11_6 ready11_7 ready11_8

private theorem credit12 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full12 full13 low12 low11 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full12 full13 low12 low11) ready12_0 ready12_1 ready12_2 ready12_3 ready12_4 ready12_5 ready12_6 ready12_7 ready12_8

private theorem credit13 : ∀ h < 6561, test 6561 6561 13 77087841 207202511 386653558 full13 full13 low13 low12 h = true :=
  merge9 (f:=test 6561 6561 13 77087841 207202511 386653558 full13 full13 low13 low12) ready13_0 ready13_1 ready13_2 ready13_3 ready13_4 ready13_5 ready13_6 ready13_7 ready13_8

private theorem coverage (c : ℕ) (hc : c ≤ 13) : ∀ h < 6561,
    test 6561 6561 13 nine.a (if c = 0 then 0 else nine.b) (if c = 0 then 0 else nine.d)
      (fullRows c) (fullRows (min 13 (c+2))) (lowRows c) (lowRows (c-1)) h = true := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact credit0
  · exact credit1
  · exact credit2
  · exact credit3
  · exact credit4
  · exact credit5
  · exact credit6
  · exact credit7
  · exact credit8
  · exact credit9
  · exact credit10
  · exact credit11
  · exact credit12
  · exact credit13

theorem supported : Support nine 206 45774 134217727 :=
  from_grid (n:=6561) (k:=13) (r:=6561) (u:=fullRows) (s:=lowRows)
    (by decide) (by decide) (by decide)
    (by change 134217727 ≤ 206 * digit (clean 6561 (full1 5)) 0
        simpa only [digit,pow_zero,Nat.div_one] using root)
    (by decide) floor0 coverage

theorem verified : Certificate nine 206 := supported.cert

#print axioms supported
#print axioms verified
end CollatzLocal.Narrow.RangePlus
end
