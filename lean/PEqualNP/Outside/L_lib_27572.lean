import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27572_aux

theorem t (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

theorem g0 {x : Fin 3} (h : x ≠ 0) : x = 1 ∨ x = 2 := by
  revert h x; decide

theorem g1 {x : Fin 3} (h : x ≠ 1) : x = 0 ∨ x = 2 := by
  revert h x; decide

theorem g2 {x : Fin 3} (h : x ≠ 2) : x = 0 ∨ x = 1 := by
  revert h x; decide

theorem f0 {x : Fin 3} (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 0 := by
  revert h1 h2 x; decide

theorem f1 {x : Fin 3} (h1 : x ≠ 0) (h2 : x ≠ 2) : x = 1 := by
  revert h1 h2 x; decide

theorem f2 {x : Fin 3} (h1 : x ≠ 0) (h2 : x ≠ 1) : x = 2 := by
  revert h1 h2 x; decide

theorem n {x : Fin 3} (h1 : x ≠ 0) (h2 : x ≠ 1) (h3 : x ≠ 2) : False := by
  revert h1 h2 h3 x; decide

def s (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem perm : ∀ a b : Fin 3, a ≠ b →
    (∀ x y : Fin 3, s a b x = s a b y → x = y) ∧ s a b a = 0 ∧ s a b b = 1 := by
  unfold s; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 : Fin 3) (e0_14 : v0 ≠ v14) (e0_19 : v0 ≠ v19) (e0_24 : v0 ≠ v24) (e0_42 : v0 ≠ v42) (e1_11 : v1 ≠ v11) (e1_26 : v1 ≠ v26) (e1_36 : v1 ≠ v36) (e1_41 : v1 ≠ v41) (e2_20 : v2 ≠ v20) (e2_32 : v2 ≠ v32) (e2_43 : v2 ≠ v43) (e3_22 : v3 ≠ v22) (e3_29 : v3 ≠ v29) (e4_7 : v4 ≠ v7) (e4_22 : v4 ≠ v22) (e4_43 : v4 ≠ v43) (e5_23 : v5 ≠ v23) (e5_25 : v5 ≠ v25) (e5_42 : v5 ≠ v42) (e6_10 : v6 ≠ v10) (e6_20 : v6 ≠ v20) (e6_34 : v6 ≠ v34) (e6_35 : v6 ≠ v35) (e7_11 : v7 ≠ v11) (e7_15 : v7 ≠ v15) (e7_41 : v7 ≠ v41) (e8_10 : v8 ≠ v10) (e8_20 : v8 ≠ v20) (e8_32 : v8 ≠ v32) (e8_44 : v8 ≠ v44) (e9_22 : v9 ≠ v22) (e9_32 : v9 ≠ v32) (e9_43 : v9 ≠ v43) (e10_33 : v10 ≠ v33) (e10_37 : v10 ≠ v37) (e10_40 : v10 ≠ v40) (e11_17 : v11 ≠ v17) (e11_38 : v11 ≠ v38) (e12_26 : v12 ≠ v26) (e12_31 : v12 ≠ v31) (e12_41 : v12 ≠ v41) (e12_45 : v12 ≠ v45) (e13_18 : v13 ≠ v18) (e13_27 : v13 ≠ v27) (e13_30 : v13 ≠ v30) (e13_39 : v13 ≠ v39) (e14_18 : v14 ≠ v18) (e14_23 : v14 ≠ v23) (e14_24 : v14 ≠ v24) (e14_25 : v14 ≠ v25) (e14_28 : v14 ≠ v28) (e15_24 : v15 ≠ v24) (e15_43 : v15 ≠ v43) (e16_26 : v16 ≠ v26) (e16_34 : v16 ≠ v34) (e16_45 : v16 ≠ v45) (e16_46 : v16 ≠ v46) (e17_18 : v17 ≠ v18) (e17_19 : v17 ≠ v19) (e17_28 : v17 ≠ v28) (e17_39 : v17 ≠ v39) (e18_38 : v18 ≠ v38) (e18_46 : v18 ≠ v46) (e19_42 : v19 ≠ v42) (e20_29 : v20 ≠ v29) (e21_38 : v21 ≠ v38) (e21_40 : v21 ≠ v40) (e21_45 : v21 ≠ v45) (e21_46 : v21 ≠ v46) (e22_31 : v22 ≠ v31) (e22_41 : v22 ≠ v41) (e23_25 : v23 ≠ v25) (e23_27 : v23 ≠ v27) (e26_33 : v26 ≠ v33) (e27_35 : v27 ≠ v35) (e27_43 : v27 ≠ v43) (e28_42 : v28 ≠ v42) (e29_35 : v29 ≠ v35) (e29_43 : v29 ≠ v43) (e30_34 : v30 ≠ v34) (e30_35 : v30 ≠ v35) (e30_46 : v30 ≠ v46) (e31_32 : v31 ≠ v32) (e31_44 : v31 ≠ v44) (e33_34 : v33 ≠ v34) (e33_36 : v33 ≠ v36) (e34_37 : v34 ≠ v37) (e36_38 : v36 ≠ v38) (e36_40 : v36 ≠ v40) (e37_39 : v37 ≠ v39) (e39_43 : v39 ≠ v43) (e40_44 : v40 ≠ v44) (e44_45 : v44 ≠ v45) (k0 : v0 = 0) (k14 : v14 = 1) : False := by
  subst k0 k14
  have e14_0 := Ne.symm e0_14
  have e19_0 := Ne.symm e0_19
  have e24_0 := Ne.symm e0_24
  have e42_0 := Ne.symm e0_42
  have e11_1 := Ne.symm e1_11
  have e26_1 := Ne.symm e1_26
  have e36_1 := Ne.symm e1_36
  have e41_1 := Ne.symm e1_41
  have e20_2 := Ne.symm e2_20
  have e32_2 := Ne.symm e2_32
  have e43_2 := Ne.symm e2_43
  have e22_3 := Ne.symm e3_22
  have e29_3 := Ne.symm e3_29
  have e7_4 := Ne.symm e4_7
  have e22_4 := Ne.symm e4_22
  have e43_4 := Ne.symm e4_43
  have e23_5 := Ne.symm e5_23
  have e25_5 := Ne.symm e5_25
  have e42_5 := Ne.symm e5_42
  have e10_6 := Ne.symm e6_10
  have e20_6 := Ne.symm e6_20
  have e34_6 := Ne.symm e6_34
  have e35_6 := Ne.symm e6_35
  have e11_7 := Ne.symm e7_11
  have e15_7 := Ne.symm e7_15
  have e41_7 := Ne.symm e7_41
  have e10_8 := Ne.symm e8_10
  have e20_8 := Ne.symm e8_20
  have e32_8 := Ne.symm e8_32
  have e44_8 := Ne.symm e8_44
  have e22_9 := Ne.symm e9_22
  have e32_9 := Ne.symm e9_32
  have e43_9 := Ne.symm e9_43
  have e33_10 := Ne.symm e10_33
  have e37_10 := Ne.symm e10_37
  have e40_10 := Ne.symm e10_40
  have e17_11 := Ne.symm e11_17
  have e38_11 := Ne.symm e11_38
  have e26_12 := Ne.symm e12_26
  have e31_12 := Ne.symm e12_31
  have e41_12 := Ne.symm e12_41
  have e45_12 := Ne.symm e12_45
  have e18_13 := Ne.symm e13_18
  have e27_13 := Ne.symm e13_27
  have e30_13 := Ne.symm e13_30
  have e39_13 := Ne.symm e13_39
  have e18_14 := Ne.symm e14_18
  have e23_14 := Ne.symm e14_23
  have e24_14 := Ne.symm e14_24
  have e25_14 := Ne.symm e14_25
  have e28_14 := Ne.symm e14_28
  have e24_15 := Ne.symm e15_24
  have e43_15 := Ne.symm e15_43
  have e26_16 := Ne.symm e16_26
  have e34_16 := Ne.symm e16_34
  have e45_16 := Ne.symm e16_45
  have e46_16 := Ne.symm e16_46
  have e18_17 := Ne.symm e17_18
  have e19_17 := Ne.symm e17_19
  have e28_17 := Ne.symm e17_28
  have e39_17 := Ne.symm e17_39
  have e38_18 := Ne.symm e18_38
  have e46_18 := Ne.symm e18_46
  have e42_19 := Ne.symm e19_42
  have e29_20 := Ne.symm e20_29
  have e38_21 := Ne.symm e21_38
  have e40_21 := Ne.symm e21_40
  have e45_21 := Ne.symm e21_45
  have e46_21 := Ne.symm e21_46
  have e31_22 := Ne.symm e22_31
  have e41_22 := Ne.symm e22_41
  have e25_23 := Ne.symm e23_25
  have e27_23 := Ne.symm e23_27
  have e33_26 := Ne.symm e26_33
  have e35_27 := Ne.symm e27_35
  have e43_27 := Ne.symm e27_43
  have e42_28 := Ne.symm e28_42
  have e35_29 := Ne.symm e29_35
  have e43_29 := Ne.symm e29_43
  have e34_30 := Ne.symm e30_34
  have e35_30 := Ne.symm e30_35
  have e46_30 := Ne.symm e30_46
  have e32_31 := Ne.symm e31_32
  have e44_31 := Ne.symm e31_44
  have e34_33 := Ne.symm e33_34
  have e36_33 := Ne.symm e33_36
  have e37_34 := Ne.symm e34_37
  have e38_36 := Ne.symm e36_38
  have e40_36 := Ne.symm e36_40
  have e39_37 := Ne.symm e37_39
  have e43_39 := Ne.symm e39_43
  have e44_40 := Ne.symm e40_44
  have e45_44 := Ne.symm e44_45
  obtain rfl:=f2 e24_0 e24_14
  rcases t v5 with rfl|rfl|rfl
  obtain rfl:=f2 e23_5 e23_14
  exact n e25_5 e25_14 e25_23
  obtain rfl:=f2 e42_0 e42_5
  obtain rfl:=f1 e19_0 e19_42
  obtain rfl:=f0 e28_14 e28_42
  obtain rfl:=f2 e17_28 e17_19
  obtain rfl:=f0 e18_14 e18_17
  rcases g1 e23_5 with rfl|rfl
  rcases g0 e13_18 with rfl|rfl
  obtain rfl:=f2 e27_23 e27_13
  obtain rfl:=f0 e39_13 e39_17
  obtain rfl:=f1 e43_39 e43_27
  obtain rfl:=f0 e15_43 e15_24
  rcases g2 e11_17 with rfl|rfl
  rcases g2 e35_27 with rfl|rfl
  obtain rfl:=f2 e29_35 e29_43
  obtain rfl:=f2 e30_35 e30_13
  obtain rfl:=f1 e46_18 e46_30
  rcases g0 e6_35 with rfl|rfl
  obtain rfl:=f0 e20_6 e20_29
  obtain rfl:=f0 e34_6 e34_30
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f2 e16_34 e16_46
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_11 e7_4
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e44_45 e44_31
  obtain rfl:=f2 e8_20 e8_44
  obtain rfl:=f0 e10_6 e10_8
  exact n e40_10 e40_44 e40_21
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  exact n e1_11 e1_26 e1_41
  obtain rfl:=f2 e8_20 e8_44
  obtain rfl:=f0 e10_6 e10_8
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f1 e8_20 e8_44
  obtain rfl:=f0 e31_22 e31_44
  exact n e32_31 e32_8 e32_2
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e32_9 e32_2
  obtain rfl:=f2 e8_20 e8_32
  obtain rfl:=f0 e10_6 e10_8
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e10_37 e10_6
  obtain rfl:=f0 e34_37 e34_6
  obtain rfl:=f2 e16_34 e16_46
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e45_44 e45_16
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_11 e7_4
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_45 e12_41
  exact n e26_12 e26_1 e26_16
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  exact n e1_11 e1_26 e1_41
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e31_32 e31_44
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_11 e7_4
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_31 e12_41
  exact n e26_12 e26_1 e26_16
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_46
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e21_40 e21_46
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e36_40 e36_33
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e10_40 e10_6
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  rcases g2 e3_29 with rfl|rfl
  obtain rfl:=f1 e22_3 e22_9
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e22_3 e22_9
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_11 e7_4
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f0 e44_8 e44_31
  exact n e45_44 e45_12 e45_16
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_12
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e31_44 e31_12
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e32_2 e32_31
  exact n e8_44 e8_20 e8_32
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_12
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  obtain rfl:=f2 e1_11 e1_26
  rcases g1 e12_26 with rfl|rfl
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f2 e7_11 e7_41
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e8_20 e8_32
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  rcases g1 e33_26 with rfl|rfl
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_1
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  rcases g2 e45_12 with rfl|rfl
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e31_32 e31_12
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_1
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e31_32 e31_12
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_1
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_1
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_11 e7_41 e7_4
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e16_46 e16_26
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f2 e44_40 e44_45
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f0 e9_43 e9_32
  exact n e22_9 e22_31 e22_41
  rcases g1 e4_43 with rfl|rfl
  rcases g1 e9_43 with rfl|rfl
  rcases g1 e2_43 with rfl|rfl
  rcases g0 e20_2 with rfl|rfl
  rcases g1 e8_20 with rfl|rfl
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_4 e22_41 e22_31
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e33_10 e33_26
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f1 e34_30 e34_37
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_10 e33_26
  exact n e36_33 e36_1 e36_38
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_4 e22_41 e22_31
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f1 e34_33 e34_37
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e22_4 e22_41
  exact n e31_12 e31_22 e31_44
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e41_12 e41_1
  exact n e22_4 e22_31 e22_41
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_4 e22_41 e22_31
  obtain rfl:=f1 e32_2 e32_8
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e10_37 e10_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_37 e34_6
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  rcases g2 e34_37 with rfl|rfl
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_34 e33_10
  exact n e36_40 e36_38 e36_33
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_8
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_4 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e40_44 e40_36
  exact n e10_33 e10_40 e10_8
  obtain rfl:=f0 e16_34 e16_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_4 e22_41 e22_31
  obtain rfl:=f0 e6_35 e6_20
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e37_39 e37_10
  obtain rfl:=f1 e34_6 e34_37
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e41_12 e41_1
  exact n e22_4 e22_31 e22_41
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_4 e22_41 e22_31
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e22_4 e22_31
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_21 e45_12
  exact n e16_26 e16_45 e16_34
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  exact n e45_21 e45_16 e45_12
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f0 e44_40 e44_31
  exact n e8_44 e8_32 e8_10
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f2 e22_4 e22_41
  exact n e31_12 e31_44 e31_22
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f0 e44_45 e44_31
  exact n e8_44 e8_32 e8_10
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f1 e32_9 e32_2
  rcases g2 e20_2 with rfl|rfl
  obtain rfl:=f2 e6_20 e6_35
  obtain rfl:=f2 e8_20 e8_32
  obtain rfl:=f2 e29_20 e29_35
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e10_37 e10_6
  obtain rfl:=f0 e34_37 e34_6
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  rcases g2 e3_29 with rfl|rfl
  rcases g2 e34_6 with rfl|rfl
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e22_3 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_34 e33_10
  exact n e36_40 e36_38 e36_33
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_3 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e40_44 e40_36
  exact n e10_33 e10_40 e10_6
  obtain rfl:=f0 e16_34 e16_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e41_12 e41_1
  exact n e22_3 e22_41 e22_31
  obtain rfl:=f2 e22_4 e22_3
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  rcases g0 e22_4 with rfl|rfl
  rcases g1 e3_22 with rfl|rfl
  rcases g1 e41_22 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e26_12 e26_1
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_31 e44_40 e44_8
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e1_11 e1_41
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  rcases g1 e41_22 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e26_12 e26_1
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_31 e44_40 e44_8
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e1_11 e1_41
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e31_32 e31_22
  rcases g2 e41_22 with rfl|rfl
  rcases g2 e3_22 with rfl|rfl
  rcases g1 e8_20 with rfl|rfl
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f1 e12_31 e12_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f1 e34_30 e34_37
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_38
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f1 e34_33 e34_37
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f0 e16_34 e16_26
  exact n e45_16 e45_12 e45_21
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f1 e1_11 e1_26
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  exact n e10_6 e10_37 e10_8
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_8
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  rcases g1 e8_20 with rfl|rfl
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f1 e12_31 e12_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f1 e34_30 e34_37
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_38
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f1 e34_33 e34_37
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f0 e16_34 e16_26
  exact n e45_16 e45_12 e45_21
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f1 e1_11 e1_26
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  exact n e10_6 e10_37 e10_8
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_8
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f2 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_6 e34_33
  exact n e16_26 e16_46 e16_34
  obtain rfl:=f1 e22_4 e22_9
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_35
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e20_2 e20_29
  rcases g1 e41_22 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e26_12 e26_1
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_31 e44_40 e44_8
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e1_11 e1_41
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  rcases g1 e41_22 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e6_35 with rfl|rfl
  obtain rfl:=f1 e20_6 e20_2
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e36_1 e36_33
  exact n e40_36 e40_10 e40_21
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e44_45 e44_8
  exact n e31_32 e31_12 e31_44
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_1 e36_33
  obtain rfl:=f0 e26_12 e26_1
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f1 e32_31 e32_2
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e32_31 e32_2
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_31 e44_40 e44_8
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e6_35 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e1_11 e1_41
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e6_35 e6_10
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases g1 e6_35 with rfl|rfl
  obtain rfl:=f1 e20_6 e20_2
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e36_1 e36_33
  exact n e40_36 e40_10 e40_21
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e44_45 e44_8
  exact n e31_32 e31_12 e31_44
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_1 e36_33
  obtain rfl:=f0 e29_35 e29_3
  rcases g0 e20_29 with rfl|rfl
  rcases g2 e32_9 with rfl|rfl
  obtain rfl:=f2 e8_32 e8_20
  obtain rfl:=f2 e31_32 e31_22
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e10_37 e10_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_37 e34_6
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e41_22 e41_1
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  rcases g2 e12_31 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  rcases g2 e10_8 with rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_8
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f1 e34_16 e34_37
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f0 e34_16 e34_37
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_8
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_38 e36_33
  rcases g1 e41_22 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e26_12 e26_1
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  exact n e40_36 e40_21 e40_10
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_31 e44_40 e44_8
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e1_11 e1_41
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e16_34 e16_26
  obtain rfl:=f2 e30_34 e30_13
  exact n e46_18 e46_16 e46_30
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases g1 e30_13 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_12
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f1 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e45_16 e45_12
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e34_33 e34_30
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e10_33 e10_6
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  exact n e10_8 e10_40 e10_33
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f0 e6_35 e6_20
  obtain rfl:=f1 e32_2 e32_9
  obtain rfl:=f0 e8_32 e8_20
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_10
  obtain rfl:=f1 e34_6 e34_37
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e16_34 e16_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e41_22 e41_1
  exact n e12_41 e12_26 e12_45
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f0 e41_22 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f1 e7_11 e7_4
  rcases g2 e22_4 with rfl|rfl
  obtain rfl:=f2 e9_22 e9_43
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e44_40 e44_45
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e31_12 e31_44
  exact n e32_8 e32_31 e32_9
  obtain rfl:=f0 e6_35 e6_10
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e32_2 e32_9
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e32_8 e32_2
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_37
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e32_2 e32_9
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_46
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f1 e32_8 e32_2
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_46
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e44_45 e44_31
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e33_26 e33_36
  obtain rfl:=f0 e34_33 e34_16
  obtain rfl:=f2 e6_34 e6_35
  exact n e10_40 e10_33 e10_6
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_35
  rcases g2 e20_29 with rfl|rfl
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f2 e6_20 e6_35
  rcases g0 e8_20 with rfl|rfl
  obtain rfl:=f0 e10_8 e10_6
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f1 e26_16 e26_33
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e12_26 e12_31
  exact n e41_12 e41_7 e41_1
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f2 e46_18 e46_16
  exact n e30_34 e30_13 e30_46
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_7
  exact n e1_11 e1_26 e1_41
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e10_37 e10_6
  obtain rfl:=f0 e34_37 e34_6
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_7
  exact n e1_11 e1_26 e1_41
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  rcases g2 e34_6 with rfl|rfl
  obtain rfl:=f2 e30_34 e30_13
  obtain rfl:=f1 e46_18 e46_30
  obtain rfl:=f2 e16_34 e16_46
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_7
  exact n e1_11 e1_26 e1_41
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_26 e33_10
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  obtain rfl:=f1 e10_40 e10_6
  obtain rfl:=f2 e33_34 e33_10
  exact n e36_40 e36_38 e36_33
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e36_38 e36_33
  exact n e40_36 e40_44 e40_21
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_8
  obtain rfl:=f2 e45_16 e45_44
  exact n e21_40 e21_38 e21_45
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  exact n e44_31 e44_45 e44_40
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e31_22 e31_44
  exact n e12_31 e12_45 e12_26
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_8 e44_45 e44_31
  obtain rfl:=f1 e46_18 e46_30
  rcases g1 e16_46 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e34_16 e34_30
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e26_1 e26_16
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  exact n e44_31 e44_45 e44_40
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e33_26 e33_10
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f0 e41_7 e41_1
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_16 e45_44
  obtain rfl:=f1 e46_18 e46_16
  rcases g2 e45_16 with rfl|rfl
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e10_6 e10_37
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e29_35 e29_3
  rcases g0 e20_29 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases g1 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  exact n e44_31 e44_45 e44_40
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e31_22 e31_44
  exact n e12_31 e12_45 e12_26
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_8 e44_45 e44_31
  obtain rfl:=f1 e46_18 e46_30
  rcases g1 e16_46 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e34_16 e34_30
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e26_1 e26_16
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_20
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  exact n e44_31 e44_45 e44_40
  obtain rfl:=f0 e6_20 e6_10
  obtain rfl:=f1 e33_26 e33_10
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f0 e41_7 e41_1
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_20 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_16 e45_44
  obtain rfl:=f1 e46_18 e46_16
  rcases g2 e45_16 with rfl|rfl
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e34_33 e34_16
  exact n e6_34 e6_20 e6_10
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_20 e8_44
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e10_6 e10_37
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f0 e6_35 e6_20
  rcases g2 e8_20 with rfl|rfl
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_10
  obtain rfl:=f1 e34_6 e34_37
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e16_34 e16_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e41_7 e41_1
  exact n e12_41 e12_26 e12_45
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f2 e34_6 e34_37
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f1 e37_39 e37_10
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e34_6 e34_37
  obtain rfl:=f2 e44_31 e44_8
  rcases g2 e16_34 with rfl|rfl
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e4_43 e4_7
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f0 e9_43 e9_22
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f2 e40_44 e40_36
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_40
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f0 e29_43 e29_20
  obtain rfl:=f1 e35_29 e35_27
  exact n e6_10 e6_35 e6_20
  obtain rfl:=f0 e31_44 e31_22
  obtain rfl:=f2 e12_31 e12_41
  obtain rfl:=f1 e26_1 e26_12
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e21_45 e21_38
  exact n e46_18 e46_21 e46_16
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_41
  obtain rfl:=f1 e16_45 e16_46
  exact n e26_1 e26_16 e26_12
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f2 e33_36 e33_26
  obtain rfl:=f1 e34_16 e34_33
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_31 e32_8
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  rcases g2 e8_32 with rfl|rfl
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f0 e29_43 e29_20
  obtain rfl:=f1 e35_29 e35_27
  obtain rfl:=f0 e6_35 e6_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f1 e45_16 e45_44
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e12_26 e12_31
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e30_13 e30_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e35_30 e35_27
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e20_6 e20_8
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  exact n e2_32 e2_43 e2_20
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f1 e45_21 e45_16
  rcases g1 e9_43 with rfl|rfl
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e34_33 e34_16
  obtain rfl:=f1 e6_34 e6_10
  obtain rfl:=f2 e20_8 e20_6
  obtain rfl:=f0 e29_43 e29_20
  exact n e35_29 e35_6 e35_27
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f0 e29_43 e29_20
  obtain rfl:=f1 e35_29 e35_27
  obtain rfl:=f0 e6_35 e6_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f1 e34_6 e34_16
  exact n e37_39 e37_34 e37_10
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f1 e22_4 e22_9
  obtain rfl:=f0 e41_22 e41_1
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e32_31 e32_9
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e34_33 e34_16
  obtain rfl:=f1 e6_34 e6_10
  obtain rfl:=f2 e20_8 e20_6
  obtain rfl:=f0 e29_43 e29_20
  exact n e35_29 e35_6 e35_27
  obtain rfl:=f1 e27_23 e27_13
  rcases g2 e30_13 with rfl|rfl
  obtain rfl:=f2 e35_30 e35_27
  rcases g1 e43_27 with rfl|rfl
  obtain rfl:=f1 e15_43 e15_24
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f1 e39_43 e39_13
  rcases g1 e37_39 with rfl|rfl
  rcases g0 e2_43 with rfl|rfl
  rcases g0 e10_37 with rfl|rfl
  obtain rfl:=f0 e6_10 e6_35
  obtain rfl:=f2 e20_6 e20_2
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e9_43 e9_32
  rcases g0 e4_43 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e22_31 e22_4
  obtain rfl:=f0 e41_12 e41_22
  rcases g0 e1_41 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f2 e46_18 e46_21
  rcases g1 e45_21 with rfl|rfl
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e41_1 e41_12
  exact n e22_31 e22_4 e22_41
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e22_31 e22_4
  obtain rfl:=f0 e41_12 e41_22
  rcases g0 e1_41 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e7_11 e7_4
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_46 e16_26
  exact n e45_16 e45_12 e45_21
  obtain rfl:=f0 e7_15 e7_4
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e22_9 e22_4
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  rcases t v22 with rfl|rfl|rfl
  rcases g0 e38_18 with rfl|rfl
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f1 e41_22 e41_7
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_38 e21_46
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e1_26 e1_41
  obtain rfl:=f0 e7_15 e7_41
  exact n e11_7 e11_1 e11_17
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  exact n e32_8 e32_2 e32_31
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e40_44 e40_10
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_22 e41_1
  exact n e7_11 e7_15 e7_41
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_22 e31_44
  exact n e32_8 e32_2 e32_31
  obtain rfl:=f1 e31_22 e31_44
  obtain rfl:=f0 e12_31 e12_26
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_12 e41_1
  exact n e7_11 e7_15 e7_41
  obtain rfl:=f2 e4_43 e4_22
  obtain rfl:=f0 e7_15 e7_4
  obtain rfl:=f2 e9_43 e9_22
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e32_2 e32_9
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f2 e41_7 e41_22
  obtain rfl:=f0 e1_11 e1_41
  obtain rfl:=f1 e8_32 e8_10
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  exact n e44_40 e44_8 e44_31
  obtain rfl:=f1 e4_43 e4_22
  rcases g1 e7_4 with rfl|rfl
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f1 e41_7 e41_22
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e21_40 e21_38
  exact n e45_21 e45_16 e45_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_31
  obtain rfl:=f1 e45_12 e45_44
  exact n e21_40 e21_45 e21_38
  rcases g1 e20_2 with rfl|rfl
  obtain rfl:=f1 e6_20 e6_10
  obtain rfl:=f1 e8_20 e8_10
  obtain rfl:=f2 e34_30 e34_6
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e12_45 e12_26
  exact n e41_1 e41_12 e41_7
  obtain rfl:=f0 e16_45 e16_34
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_7
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f1 e36_1 e36_38
  exact n e40_21 e40_36 e40_10
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e41_1 e41_7
  exact n e12_41 e12_45 e12_26
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f1 e40_44 e40_10
  obtain rfl:=f0 e12_31 e12_45
  obtain rfl:=f1 e41_12 e41_7
  rcases g1 e1_41 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_7
  obtain rfl:=f2 e36_1 e36_40
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f1 e26_12 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  rcases g1 e32_2 with rfl|rfl
  obtain rfl:=f1 e8_32 e8_10
  obtain rfl:=f1 e31_32 e31_22
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f1 e40_36 e40_10
  rcases g0 e1_36 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_46
  exact n e26_33 e26_16 e26_12
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_7
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_38 e21_46
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f0 e33_34 e33_10
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_7
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_41 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f0 e11_1 e11_7
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f0 e21_38 e21_45
  obtain rfl:=f1 e40_21 e40_10
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  rcases g2 e11_7 with rfl|rfl
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e31_12 e31_22
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_31 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e38_18 e38_11
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e31_12 e31_22
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_40 e44_31
  exact n e45_12 e45_21 e45_44
  obtain rfl:=f0 e20_29 e20_2
  obtain rfl:=f1 e6_20 e6_35
  obtain rfl:=f2 e10_37 e10_6
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e8_20 e8_10
  obtain rfl:=f0 e32_8 e32_2
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f1 e40_36 e40_10
  rcases g0 e1_36 with rfl|rfl
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f2 e7_41 e7_15
  obtain rfl:=f1 e22_41 e22_31
  exact n e4_43 e4_22 e4_7
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f1 e31_32 e31_44
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_34
  exact n e26_33 e26_16 e26_12
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_38 e21_46
  obtain rfl:=f1 e34_30 e34_37
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e10_6 e10_37
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e9_43 e9_32
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e22_31 e22_9
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_40
  obtain rfl:=f0 e41_12 e41_22
  exact n e1_41 e1_36 e1_26
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e22_31 e22_9
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e41_12 e41_22
  exact n e1_41 e1_36 e1_26
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  exact n e45_16 e45_12 e45_21
  rcases g2 e6_35 with rfl|rfl
  rcases g0 e20_6 with rfl|rfl
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f0 e29_20 e29_35
  rcases g1 e8_20 with rfl|rfl
  rcases g2 e9_43 with rfl|rfl
  rcases g0 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_9 e22_3
  rcases g2 e31_22 with rfl|rfl
  rcases g2 e11_17 with rfl|rfl
  rcases g0 e7_11 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g2 e41_7 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f2 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e41_1 e41_22
  exact n e12_31 e12_41 e12_26
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f0 e41_12 e41_22
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f2 e44_8 e44_31
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e40_36 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  rcases g0 e1_36 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e41_1 e41_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e33_26 e33_36
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_38 e21_46
  obtain rfl:=f1 e22_9 e22_3
  obtain rfl:=f0 e4_22 e4_43
  rcases g2 e11_17 with rfl|rfl
  rcases g1 e41_22 with rfl|rfl
  rcases g1 e31_22 with rfl|rfl
  rcases g0 e7_4 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f1 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_33
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_34
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f1 e1_11 e1_41
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e46_18 e46_21
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f1 e44_8 e44_31
  exact n e45_12 e45_44 e45_21
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f1 e12_31 e12_41
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f2 e21_45 e21_40
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_10
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f2 e7_4 e7_11
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e41_22 e41_7
  obtain rfl:=f2 e1_41 e1_11
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_38
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f2 e32_2 e32_9
  rcases g0 e3_29 with rfl|rfl
  rcases g1 e22_3 with rfl|rfl
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e44_8 e44_31
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e40_36 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  rcases g0 e1_36 with rfl|rfl
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_22 e41_1
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e7_11 e7_4
  exact n e41_22 e41_1 e41_7
  rcases g2 e11_17 with rfl|rfl
  rcases g0 e7_11 with rfl|rfl
  obtain rfl:=f0 e41_7 e41_22
  rcases g2 e31_22 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_7
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_8 e44_31
  exact n e45_12 e45_21 e45_44
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_46
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e31_44 e31_22
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e38_18 e38_11
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e41_1 e41_22
  exact n e12_45 e12_41 e12_26
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e31_44 e31_22
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f0 e41_12 e41_22
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e22_9 e22_3
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e4_22 e4_43
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e40_36 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  rcases g0 e1_36 with rfl|rfl
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_22 e41_1
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f2 e12_45 e12_31
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e7_11 e7_4
  exact n e41_22 e41_1 e41_7
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  rcases g0 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_9 e22_3
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f0 e41_12 e41_22
  obtain rfl:=f1 e1_41 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f0 e41_12 e41_22
  obtain rfl:=f1 e1_41 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_46
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f1 e22_9 e22_3
  obtain rfl:=f0 e4_22 e4_43
  rcases g2 e11_17 with rfl|rfl
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e41_22 e41_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_8
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_44 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e7_4 e7_11
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e41_22 e41_7
  obtain rfl:=f2 e1_41 e1_11
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_38
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  rcases g2 e8_20 with rfl|rfl
  rcases g0 e32_8 with rfl|rfl
  obtain rfl:=f0 e9_32 e9_43
  rcases g1 e31_32 with rfl|rfl
  rcases g2 e4_43 with rfl|rfl
  rcases g0 e7_4 with rfl|rfl
  obtain rfl:=f0 e11_7 e11_17
  rcases g1 e41_7 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f1 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_46
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  exact n e10_6 e10_40 e10_33
  rcases g2 e41_7 with rfl|rfl
  rcases g2 e11_7 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f2 e38_18 e38_11
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_38
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f2 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  rcases g1 e1_41 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_7
  obtain rfl:=f2 e36_1 e36_40
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e1_26 e1_41
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_7
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f2 e22_9 e22_4
  rcases g1 e7_4 with rfl|rfl
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f1 e41_7 e41_22
  obtain rfl:=f2 e12_31 e12_41
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_38
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_38
  rcases g2 e3_22 with rfl|rfl
  rcases g2 e11_7 with rfl|rfl
  rcases g2 e41_7 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f2 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e41_1 e41_7
  exact n e12_31 e12_41 e12_26
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f0 e41_12 e41_7
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  exact n e10_6 e10_33 e10_40
  rcases g2 e11_7 with rfl|rfl
  rcases g2 e41_7 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e1_11 e1_41
  obtain rfl:=f2 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e41_1 e41_7
  exact n e12_31 e12_41 e12_26
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f0 e41_12 e41_7
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f0 e4_22 e4_43
  rcases g2 e12_31 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f1 e7_4 e7_41
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  rcases g2 e1_26 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_33
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_34
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  rcases g2 e11_17 with rfl|rfl
  rcases g0 e7_11 with rfl|rfl
  obtain rfl:=f0 e4_7 e4_43
  rcases g1 e41_7 with rfl|rfl
  rcases g2 e31_32 with rfl|rfl
  rcases g2 e9_32 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e22_4 e22_9
  rcases g2 e3_22 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f1 e12_31 e12_41
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_46
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  exact n e10_6 e10_40 e10_33
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_7
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e44_8 e44_31
  exact n e45_12 e45_21 e45_44
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_46
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e31_44 e31_32
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e38_18 e38_11
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e34_6 e34_16
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  exact n e10_6 e10_33 e10_40
  obtain rfl:=f2 e10_6 e10_8
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e40_36 e40_10
  rcases g1 e26_33 with rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e1_26 e1_41
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  exact n e11_7 e11_1 e11_17
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f2 e7_11 e7_4
  exact n e41_22 e41_1 e41_7
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_26
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f0 e41_1 e41_22
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_26
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f1 e1_11 e1_36
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_8 e32_31
  exact n e9_32 e9_22 e9_43
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_10
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_38 e21_46
  obtain rfl:=f2 e34_30 e34_6
  rcases g1 e10_6 with rfl|rfl
  obtain rfl:=f1 e33_10 e33_34
  rcases g2 e11_17 with rfl|rfl
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e26_12 e26_33
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  exact n e2_20 e2_32 e2_43
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_44
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e22_9 e22_31
  exact n e41_22 e41_12 e41_1
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_38
  rcases g1 e20_6 with rfl|rfl
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f1 e8_20 e8_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e36_1 e36_40
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f0 e11_1 e11_17
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_21 e45_12
  exact n e16_26 e16_45 e16_34
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  rcases g2 e37_10 with rfl|rfl
  rcases g2 e11_17 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e1_11 e1_26
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_40 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_45 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f1 e9_22 e9_43
  exact n e32_8 e32_9 e32_31
  rcases g2 e11_17 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e1_11 e1_26
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_40 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_45 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f1 e9_22 e9_43
  exact n e32_8 e32_9 e32_31
  obtain rfl:=f2 e46_18 e46_30
  rcases g0 e38_18 with rfl|rfl
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f0 e21_38 e21_46
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  rcases g1 e43_27 with rfl|rfl
  obtain rfl:=f1 e15_43 e15_24
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e41_12 e41_7
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f1 e9_43 e9_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e2_43 e2_32
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e20_8 e20_2
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e2_32 e2_43
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f0 e44_40 e44_45
  exact n e8_44 e8_32 e8_10
  obtain rfl:=f2 e20_2 e20_6
  obtain rfl:=f0 e8_32 e8_20
  obtain rfl:=f2 e10_8 e10_6
  obtain rfl:=f1 e40_21 e40_10
  exact n e44_8 e44_40 e44_45
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e29_20 e29_43
  exact n e35_29 e35_27 e35_6
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f0 e29_20 e29_43
  exact n e35_29 e35_27 e35_6
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f2 e34_16 e34_30
  obtain rfl:=f0 e36_38 e36_1
  exact n e33_36 e33_26 e33_34
  obtain rfl:=f1 e1_11 e1_26
  rcases t v4 with rfl|rfl|rfl
  obtain rfl:=f2 e43_4 e43_27
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f1 e33_36 e33_26
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f0 e12_31 e12_26
  obtain rfl:=f2 e22_4 e22_31
  exact n e41_12 e41_1 e41_22
  obtain rfl:=f1 e22_4 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  rcases g1 e8_32 with rfl|rfl
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e33_10 e33_26
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  obtain rfl:=f0 e6_20 e6_35
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f2 e7_11 e7_4
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f1 e33_36 e33_26
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f0 e9_32 e9_22
  obtain rfl:=f2 e43_9 e43_4
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f1 e7_11 e7_4
  obtain rfl:=f0 e15_7 e15_24
  exact n e43_15 e43_27 e43_4
  rcases g1 e43_27 with rfl|rfl
  obtain rfl:=f1 e15_43 e15_24
  obtain rfl:=f1 e39_43 e39_13
  rcases g1 e34_30 with rfl|rfl
  obtain rfl:=f1 e16_34 e16_46
  obtain rfl:=f2 e37_34 e37_39
  rcases g1 e26_16 with rfl|rfl
  rcases g0 e4_43 with rfl|rfl
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e22_31 e22_4
  obtain rfl:=f1 e9_43 e9_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f1 e2_43 e2_32
  rcases g0 e6_34 with rfl|rfl
  obtain rfl:=f0 e10_6 e10_37
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f1 e21_45 e21_38
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f1 e8_20 e8_32
  obtain rfl:=f0 e10_8 e10_6
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f1 e21_45 e21_38
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f2 e32_8 e32_31
  exact n e2_43 e2_20 e2_32
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e1_26 e1_41
  obtain rfl:=f0 e7_4 e7_41
  exact n e11_7 e11_1 e11_17
  obtain rfl:=f0 e7_15 e7_4
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e41_7 e41_1
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f0 e22_41 e22_4
  obtain rfl:=f1 e31_22 e31_12
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f2 e32_8 e32_31
  exact n e2_43 e2_20 e2_32
  obtain rfl:=f1 e33_34 e33_26
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e10_33 e10_37
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f1 e9_43 e9_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_38
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e37_39 e37_34
  rcases g0 e10_37 with rfl|rfl
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f2 e35_6 e35_27
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e9_43 e9_32
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f2 e22_31 e22_9
  exact n e41_1 e41_12 e41_22
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_10
  exact n e44_8 e44_45 e44_40
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  rcases g0 e1_26 with rfl|rfl
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e7_11 e7_15
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e4_43 e4_7
  exact n e22_41 e22_4 e22_31
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f2 e7_41 e7_15
  obtain rfl:=f1 e22_41 e22_31
  exact n e4_43 e4_22 e4_7
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  rcases t v41 with rfl|rfl|rfl
  obtain rfl:=f1 e1_41 e1_26
  obtain rfl:=f2 e7_41 e7_15
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f0 e1_41 e1_26
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  obtain rfl:=f0 e7_15 e7_41
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f1 e22_31 e22_41
  obtain rfl:=f2 e9_43 e9_22
  obtain rfl:=f1 e32_31 e32_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  obtain rfl:=f0 e12_31 e12_26
  obtain rfl:=f2 e44_40 e44_31
  exact n e45_12 e45_21 e45_44
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  rcases g2 e16_46 with rfl|rfl
  obtain rfl:=f2 e34_16 e34_30
  rcases g2 e33_34 with rfl|rfl
  obtain rfl:=f1 e36_33 e36_38
  rcases g0 e45_16 with rfl|rfl
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_36 e1_41
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f1 e7_4 e7_41
  exact n e11_1 e11_7 e11_17
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f2 e40_44 e40_36
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e32_31 e32_8
  exact n e2_32 e2_20 e2_43
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f0 e4_22 e4_43
  rcases g1 e1_36 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_22
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e41_22 e41_1
  exact n e12_41 e12_26 e12_31
  obtain rfl:=f2 e10_33 e10_8
  obtain rfl:=f0 e40_36 e40_10
  exact n e44_40 e44_8 e44_31
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f0 e4_22 e4_43
  rcases g1 e1_36 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_22
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e41_22 e41_1
  exact n e12_41 e12_26 e12_31
  obtain rfl:=f2 e26_16 e26_33
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f2 e7_11 e7_4
  exact n e41_22 e41_1 e41_7
  obtain rfl:=f0 e9_22 e9_43
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f2 e10_8 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f0 e12_45 e12_26
  exact n e31_12 e31_22 e31_44
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e45_16 e45_44
  exact n e12_31 e12_45 e12_26
  obtain rfl:=f0 e10_33 e10_8
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e6_10 e6_34
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f0 e41_1 e41_22
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f2 e40_36 e40_44
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f1 e32_31 e32_8
  exact n e2_20 e2_32 e2_43
  rcases g2 e21_38 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  rcases g0 e40_21 with rfl|rfl
  obtain rfl:=f0 e36_40 e36_38
  obtain rfl:=f0 e44_40 e44_45
  rcases t v41 with rfl|rfl|rfl
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_44 e8_32
  obtain rfl:=f0 e10_40 e10_8
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f2 e1_36 e1_41
  obtain rfl:=f0 e12_41 e12_45
  exact n e26_12 e26_16 e26_1
  obtain rfl:=f1 e1_36 e1_41
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_44 e8_32
  obtain rfl:=f0 e10_40 e10_8
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  exact n e6_10 e6_20 e6_35
  rcases g2 e12_45 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_16
  rcases g2 e1_26 with rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e33_36 e33_26
  obtain rfl:=f2 e34_33 e34_16
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_34
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f1 e33_36 e33_26
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e35_29 e35_27
  exact n e6_10 e6_20 e6_35
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  exact n e20_6 e20_2 e20_8
  obtain rfl:=f0 e10_6 e10_40
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e1_11 e1_41
  obtain rfl:=f2 e26_1 e26_12
  obtain rfl:=f1 e33_10 e33_26
  exact n e36_1 e36_33 e36_38
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e1_11 e1_41
  obtain rfl:=f2 e26_1 e26_12
  obtain rfl:=f1 e33_10 e33_26
  exact n e36_1 e36_33 e36_38
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f0 e35_27 e35_6
  obtain rfl:=f1 e29_35 e29_43
  obtain rfl:=f0 e20_29 e20_6
  obtain rfl:=f1 e2_20 e2_43
  rcases g0 e8_20 with rfl|rfl
  obtain rfl:=f0 e10_8 e10_6
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e1_11 e1_41
  obtain rfl:=f2 e26_1 e26_12
  obtain rfl:=f1 e33_10 e33_26
  exact n e36_1 e36_33 e36_38
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  obtain rfl:=f1 e11_7 e11_17
  obtain rfl:=f0 e1_11 e1_41
  obtain rfl:=f2 e26_1 e26_12
  obtain rfl:=f1 e33_34 e33_26
  exact n e36_1 e36_33 e36_38
  rcases g2 e29_43 with rfl|rfl
  obtain rfl:=f2 e35_29 e35_27
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f2 e34_33 e34_16
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f1 e9_22 e9_43
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f2 e32_8 e32_9
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f0 e45_16 e45_44
  exact n e12_45 e12_31 e12_26
  obtain rfl:=f2 e10_33 e10_8
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f1 e12_45 e12_26
  exact n e31_22 e31_12 e31_44
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f0 e32_9 e32_8
  exact n e2_32 e2_20 e2_43
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f2 e7_4 e7_11
  exact n e41_1 e41_22 e41_7
  obtain rfl:=f1 e41_1 e41_22
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e45_12 e45_16
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f2 e40_44 e40_21
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e32_31 e32_8
  exact n e2_32 e2_20 e2_43
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  rcases g2 e12_45 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_16
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_8 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e1_36 e1_41
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  exact n e11_7 e11_1 e11_17
  obtain rfl:=f0 e26_16 e26_33
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e6_34 e6_35
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e1_26 e1_41
  obtain rfl:=f1 e4_22 e4_43
  obtain rfl:=f0 e7_4 e7_41
  exact n e11_7 e11_1 e11_17
  rcases g2 e2_43 with rfl|rfl
  obtain rfl:=f2 e20_2 e20_29
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f2 e32_2 e32_9
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f0 e12_31 e12_26
  obtain rfl:=f2 e45_12 e45_16
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f1 e8_44 e8_20
  obtain rfl:=f2 e10_33 e10_8
  exact n e40_44 e40_21 e40_10
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f2 e7_4 e7_11
  exact n e41_1 e41_22 e41_7
  obtain rfl:=f1 e41_1 e41_22
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e45_12 e45_16
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f1 e8_44 e8_20
  obtain rfl:=f2 e10_33 e10_8
  exact n e40_44 e40_21 e40_10
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f0 e12_31 e12_45
  obtain rfl:=f2 e26_12 e26_16
  obtain rfl:=f1 e1_36 e1_26
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e22_31 e22_41
  exact n e4_22 e4_7 e4_43
  obtain rfl:=f0 e26_16 e26_33
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e6_34 e6_20
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  exact n e31_44 e31_12 e31_32
  rcases g2 e9_43 with rfl|rfl
  obtain rfl:=f2 e32_9 e32_2
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f0 e12_31 e12_45
  obtain rfl:=f2 e22_9 e22_31
  obtain rfl:=f2 e26_12 e26_16
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f1 e41_12 e41_22
  exact n e1_36 e1_41 e1_26
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f2 e20_8 e20_2
  obtain rfl:=f0 e6_10 e6_20
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  rcases g2 e4_43 with rfl|rfl
  obtain rfl:=f2 e7_4 e7_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_8 e44_31
  exact n e45_12 e45_16 e45_44
  obtain rfl:=f2 e22_9 e22_4
  obtain rfl:=f1 e41_1 e41_22
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_8 e44_31
  exact n e45_12 e45_16 e45_44
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  rcases g2 e4_43 with rfl|rfl
  obtain rfl:=f2 e7_4 e7_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_40 e44_31
  exact n e45_12 e45_16 e45_44
  obtain rfl:=f2 e22_9 e22_4
  obtain rfl:=f1 e41_1 e41_22
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_40 e44_31
  exact n e45_12 e45_16 e45_44
  rcases g1 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_3 e22_9
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e40_44 e40_21
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f0 e12_31 e12_45
  obtain rfl:=f2 e26_12 e26_16
  obtain rfl:=f1 e41_12 e41_22
  obtain rfl:=f0 e1_41 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e33_36 e33_26
  obtain rfl:=f2 e34_33 e34_16
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f2 e8_44 e8_10
  exact n e20_6 e20_2 e20_8
  obtain rfl:=f0 e31_44 e31_22
  obtain rfl:=f2 e32_31 e32_2
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e20_8 e20_2
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e6_10 e6_20
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e12_31 e12_26
  exact n e41_1 e41_12 e41_22
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e12_31 e12_26
  exact n e41_1 e41_12 e41_22
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f1 e36_40 e36_38
  rcases g1 e1_36 with rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e41_1 e41_22
  exact n e12_45 e12_41 e12_26
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e10_40 e10_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f0 e8_10 e8_44
  exact n e20_8 e20_2 e20_6
  obtain rfl:=f0 e22_9 e22_3
  obtain rfl:=f1 e4_22 e4_43
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e33_36 e33_26
  obtain rfl:=f2 e34_33 e34_16
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f0 e45_16 e45_44
  exact n e12_45 e12_31 e12_26
  obtain rfl:=f2 e10_33 e10_8
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f1 e12_45 e12_26
  exact n e31_22 e31_12 e31_44
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e20_2 e20_8
  exact n e6_20 e6_10 e6_34
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e41_22 e41_1
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e41_22 e41_1
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f1 e31_22 e31_12
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e10_40 e10_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f0 e8_10 e8_44
  exact n e20_8 e20_2 e20_6
  rcases g0 e13_18 with rfl|rfl
  obtain rfl:=f0 e27_13 e27_23
  obtain rfl:=f0 e39_13 e39_17
  rcases g1 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases g2 e10_37 with rfl|rfl
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f1 e35_27 e35_6
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  rcases t v41 with rfl|rfl|rfl
  obtain rfl:=f1 e22_41 e22_9
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e45_44 e45_12
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f2 e7_15 e7_41
  obtain rfl:=f0 e22_41 e22_9
  exact n e4_22 e4_43 e4_7
  obtain rfl:=f1 e7_15 e7_41
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e44_8 e44_31
  exact n e45_44 e45_12 e45_16
  rcases g2 e15_24 with rfl|rfl
  rcases g0 e43_15 with rfl|rfl
  rcases t v41 with rfl|rfl|rfl
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_10 e40_44 e40_21
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_41 e22_31 e22_9
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_12 e26_33
  obtain rfl:=f2 e7_15 e7_41
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f2 e12_31 e12_41
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e21_45 e21_40
  exact n e46_18 e46_21 e46_16
  obtain rfl:=f1 e7_15 e7_41
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e26_12 e26_33
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_26 e1_41
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f1 e7_4 e7_41
  exact n e11_1 e11_7 e11_17
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_15 e7_41
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  rcases t v12 with rfl|rfl|rfl
  rcases g0 e38_18 with rfl|rfl
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f0 e36_38 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e26_12 e26_33
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f2 e7_11 e7_41
  rcases g1 e22_41 with rfl|rfl
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f2 e43_27 e43_4
  obtain rfl:=f1 e9_22 e9_43
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f2 e32_8 e32_9
  obtain rfl:=f1 e44_8 e44_40
  exact n e31_12 e31_44 e31_32
  obtain rfl:=f0 e32_9 e32_8
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f1 e9_32 e9_22
  obtain rfl:=f2 e43_27 e43_9
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  rcases t v7 with rfl|rfl|rfl
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  rcases g0 e31_12 with rfl|rfl
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_12 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e33_10 e33_26
  exact n e36_33 e36_1 e36_38
  obtain rfl:=f1 e41_12 e41_7
  rcases g1 e22_41 with rfl|rfl
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f2 e43_27 e43_4
  obtain rfl:=f1 e9_22 e9_43
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f2 e32_8 e32_9
  obtain rfl:=f1 e44_8 e44_40
  exact n e31_12 e31_44 e31_32
  obtain rfl:=f0 e32_9 e32_8
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f1 e9_32 e9_22
  obtain rfl:=f2 e43_27 e43_9
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_40
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  rcases g0 e2_32 with rfl|rfl
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f2 e43_27 e43_2
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e29_20 e29_43
  exact n e35_27 e35_29 e35_6
  obtain rfl:=f1 e43_27 e43_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_12
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_15 e7_41 e7_4
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  rcases g2 e12_45 with rfl|rfl
  rcases t v7 with rfl|rfl|rfl
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  rcases g0 e31_12 with rfl|rfl
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_12 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e33_10 e33_26
  exact n e36_33 e36_1 e36_38
  obtain rfl:=f1 e41_12 e41_7
  rcases g0 e31_12 with rfl|rfl
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e32_31 e32_8
  rcases g0 e2_32 with rfl|rfl
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f2 e43_27 e43_2
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e29_20 e29_43
  exact n e35_27 e35_29 e35_6
  obtain rfl:=f1 e43_27 e43_2
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f2 e43_27 e43_4
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_27 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f2 e44_40 e44_45
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f0 e15_7 e15_24
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f0 e22_31 e22_41
  obtain rfl:=f2 e4_22 e4_7
  obtain rfl:=f1 e9_22 e9_32
  exact n e43_15 e43_9 e43_4
  obtain rfl:=f1 e37_39 e37_34
  rcases g1 e10_37 with rfl|rfl
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f2 e35_27 e35_6
  rcases g0 e43_27 with rfl|rfl
  obtain rfl:=f0 e29_43 e29_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e9_43 e9_32
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e26_12 e26_33
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e22_9 e22_31
  obtain rfl:=f1 e41_12 e41_22
  obtain rfl:=f0 e1_41 e1_26
  obtain rfl:=f0 e4_43 e4_22
  obtain rfl:=f2 e7_4 e7_41
  obtain rfl:=f1 e11_1 e11_7
  obtain rfl:=f2 e36_1 e36_33
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  rcases g2 e11_17 with rfl|rfl
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e26_12 e26_33
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  exact n e2_20 e2_32 e2_43
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e31_32 e31_44
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e22_9 e22_31
  exact n e41_22 e41_12 e41_1
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_38
  rcases g2 e6_10 with rfl|rfl
  rcases g2 e8_10 with rfl|rfl
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e32_8 e32_31
  exact n e9_22 e9_32 e9_43
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f2 e44_8 e44_45
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f1 e36_1 e36_38
  exact n e40_21 e40_36 e40_10
  obtain rfl:=f0 e11_1 e11_17
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e15_7 e15_24
  obtain rfl:=f0 e22_31 e22_41
  obtain rfl:=f2 e4_22 e4_7
  obtain rfl:=f1 e9_22 e9_32
  exact n e43_15 e43_9 e43_4
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_18 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  rcases t v41 with rfl|rfl|rfl
  obtain rfl:=f2 e1_41 e1_36
  obtain rfl:=f1 e12_41 e12_45
  exact n e26_33 e26_12 e26_1
  obtain rfl:=f0 e12_41 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f1 e43_27 e43_9
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f0 e7_41 e7_4
  exact n e15_7 e15_43 e15_24
  obtain rfl:=f0 e1_36 e1_41
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_44
  obtain rfl:=f1 e32_8 e32_31
  exact n e9_22 e9_32 e9_43
  obtain rfl:=f2 e20_6 e20_8
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e36_1 e36_40
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f0 e11_1 e11_17
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e15_7 e15_24
  rcases g2 e2_20 with rfl|rfl
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f0 e22_31 e22_41
  obtain rfl:=f2 e4_22 e4_7
  obtain rfl:=f1 e9_22 e9_32
  exact n e43_2 e43_9 e43_4
  obtain rfl:=f2 e43_15 e43_2
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e2_32 e2_20
  obtain rfl:=f2 e43_27 e43_2
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_21 e45_12
  exact n e16_26 e16_45 e16_34
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e2_32 e2_20
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f2 e43_27 e43_2
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f1 e22_31 e22_41
  obtain rfl:=f2 e43_27 e43_15
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e15_7 e15_24
  rcases g2 e2_20 with rfl|rfl
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f0 e22_31 e22_41
  obtain rfl:=f2 e4_22 e4_7
  obtain rfl:=f1 e9_22 e9_32
  exact n e43_2 e43_9 e43_4
  obtain rfl:=f2 e43_15 e43_2
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f2 e35_27 e35_6
  rcases g1 e20_6 with rfl|rfl
  obtain rfl:=f1 e8_20 e8_10
  obtain rfl:=f1 e29_20 e29_35
  obtain rfl:=f2 e43_27 e43_29
  obtain rfl:=f1 e2_20 e2_43
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v1 with rfl|rfl|rfl
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e36_1 e36_40
  exact n e38_18 e38_11 e38_36
  obtain rfl:=f0 e11_1 e11_17
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_21 e45_12
  exact n e16_26 e16_45 e16_34
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e32_2 e32_31
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  rcases g0 e43_27 with rfl|rfl
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f0 e15_43 e15_24
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f2 e9_22 e9_43
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f1 e32_2 e32_9
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_44 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_34
  rcases g2 e11_17 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases g2 e8_10 with rfl|rfl
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f0 e41_22 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f0 e44_45 e44_31
  exact n e8_44 e8_32 e8_10
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f2 e38_18 e38_11
  obtain rfl:=f0 e41_22 e41_7
  obtain rfl:=f2 e1_41 e1_11
  rcases g2 e16_34 with rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f1 e21_40 e21_38
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  exact n e32_2 e32_8 e32_31
  obtain rfl:=f0 e4_43 e4_22
  rcases g0 e7_4 with rfl|rfl
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f0 e41_7 e41_22
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_12 e26_1
  exact n e33_26 e33_36 e33_10
  rcases g0 e32_2 with rfl|rfl
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f0 e31_32 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e1_26 e1_36
  exact n e11_1 e11_38 e11_7
  obtain rfl:=f2 e38_18 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f0 e33_36 e33_10
  rcases g1 e1_36 with rfl|rfl
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f2 e12_31 e12_41
  obtain rfl:=f1 e26_1 e26_12
  obtain rfl:=f0 e45_21 e45_12
  exact n e16_45 e16_26 e16_34
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e11_38 e11_7
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  rcases g2 e11_7 with rfl|rfl
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e31_12 e31_22
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e41_1 e41_7
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_31 e44_40
  exact n e45_21 e45_12 e45_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e38_18 e38_11
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e31_12 e31_22
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_22
  exact n e44_40 e44_31 e44_45
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e12_41 e12_26
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_40 e44_31
  exact n e45_12 e45_21 e45_44
  rcases g2 e11_17 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_12
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e1_11 e1_26
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_40 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f0 e22_9 e22_31
  obtain rfl:=f2 e41_22 e41_1
  obtain rfl:=f1 e4_22 e4_43
  exact n e7_11 e7_4 e7_41
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e4_7 e4_43
  obtain rfl:=f1 e22_4 e22_41
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_45 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f0 e9_22 e9_43
  exact n e32_9 e32_8 e32_31
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e33_26 e33_10
  exact n e36_33 e36_38 e36_1
  obtain rfl:=f2 e38_18 e38_11
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e1_26 e1_11
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f1 e36_1 e36_38
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  rcases g2 e12_26 with rfl|rfl
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f1 e9_22 e9_43
  exact n e32_8 e32_9 e32_31
  obtain rfl:=f1 e35_27 e35_30
  obtain rfl:=f1 e46_18 e46_30
  rcases g0 e37_39 with rfl|rfl
  obtain rfl:=f0 e34_37 e34_30
  obtain rfl:=f2 e6_34 e6_35
  obtain rfl:=f0 e10_37 e10_6
  obtain rfl:=f2 e16_34 e16_46
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e45_44 e45_16
  rcases g0 e43_27 with rfl|rfl
  obtain rfl:=f0 e15_43 e15_24
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_45 e12_41
  exact n e26_12 e26_1 e26_16
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_26 e1_41
  obtain rfl:=f1 e7_15 e7_41
  exact n e11_1 e11_7 e11_17
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_26 e1_41
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f1 e7_4 e7_41
  exact n e11_1 e11_7 e11_17
  obtain rfl:=f2 e40_10 e40_44
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e31_32 e31_44
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_31 e12_41
  exact n e26_12 e26_1 e26_16
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e21_40 e21_46
  obtain rfl:=f1 e38_18 e38_21
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f1 e34_33 e34_30
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e41_12 e41_1
  obtain rfl:=f2 e44_40 e44_45
  obtain rfl:=f1 e7_11 e7_41
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f0 e15_7 e15_24
  obtain rfl:=f1 e31_12 e31_44
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f0 e22_31 e22_41
  obtain rfl:=f2 e4_22 e4_7
  obtain rfl:=f1 e9_22 e9_32
  exact n e43_15 e43_9 e43_4
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_35
  rcases g2 e15_24 with rfl|rfl
  rcases g1 e44_40 with rfl|rfl
  rcases g1 e36_40 with rfl|rfl
  rcases g0 e43_15 with rfl|rfl
  rcases g0 e45_44 with rfl|rfl
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_45 e12_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  exact n e16_34 e16_45 e16_26
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f1 e1_36 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  exact n e16_34 e16_45 e16_26
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f0 e16_46 e16_45
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f1 e26_16 e26_33
  obtain rfl:=f2 e1_36 e1_26
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f2 e7_15 e7_41
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f1 e22_9 e22_31
  rcases g2 e12_31 with rfl|rfl
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f1 e1_36 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  exact n e16_34 e16_46 e16_26
  obtain rfl:=f2 e45_44 e45_12
  obtain rfl:=f0 e16_46 e16_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f1 e33_10 e33_36
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e38_18 e38_36
  obtain rfl:=f0 e11_38 e11_17
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f0 e26_33 e26_16
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e41_1 e41_12
  obtain rfl:=f2 e22_41 e22_31
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e32_2 e32_31
  exact n e8_10 e8_20 e8_32
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f2 e29_20 e29_35
  exact n e43_15 e43_2 e43_29
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f1 e43_15 e43_2
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_15 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e31_32 e31_44
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_31 e12_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f1 e33_10 e33_26
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e45_12 e45_44
  exact n e16_34 e16_45 e16_26
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f2 e7_4 e7_15
  obtain rfl:=f0 e41_22 e41_7
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f2 e45_44 e45_12
  obtain rfl:=f0 e16_46 e16_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f1 e33_10 e33_26
  exact n e34_16 e34_33 e34_6
  obtain rfl:=f0 e21_46 e21_40
  rcases g2 e34_30 with rfl|rfl
  obtain rfl:=f2 e6_34 e6_35
  obtain rfl:=f2 e16_34 e16_46
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f0 e44_45 e44_40
  rcases g0 e43_27 with rfl|rfl
  obtain rfl:=f0 e15_43 e15_24
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f1 e7_15 e7_4
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f0 e12_45 e12_41
  exact n e26_12 e26_1 e26_16
  obtain rfl:=f2 e31_44 e31_22
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_26 e1_41
  obtain rfl:=f1 e7_15 e7_41
  exact n e11_1 e11_7 e11_17
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_44 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f1 e26_12 e26_16
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e1_26 e1_41
  obtain rfl:=f0 e4_22 e4_43
  obtain rfl:=f1 e7_4 e7_41
  exact n e11_1 e11_7 e11_17
  rcases t v12 with rfl|rfl|rfl
  rcases t v7 with rfl|rfl|rfl
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e29_35 e29_43
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_4 e22_31
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e20_29 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e22_9 e22_4
  exact n e31_12 e31_32 e31_22
  obtain rfl:=f0 e11_7 e11_17
  obtain rfl:=f2 e41_12 e41_7
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e33_34 e33_26
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f1 e41_12 e41_7
  rcases t v9 with rfl|rfl|rfl
  obtain rfl:=f2 e22_9 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_9 e43_29
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f2 e43_27 e43_9
  obtain rfl:=f0 e29_35 e29_43
  rcases g2 e2_43 with rfl|rfl
  obtain rfl:=f2 e32_2 e32_9
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f2 e20_29 e20_2
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e10_6 e10_37
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e44_8 e44_40
  exact n e31_12 e31_44 e31_32
  obtain rfl:=f0 e22_41 e22_9
  obtain rfl:=f1 e43_27 e43_9
  exact n e4_22 e4_43 e4_7
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f1 e36_33 e36_40
  obtain rfl:=f0 e1_36 e1_26
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f1 e11_1 e11_17
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e22_4 e22_41
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  exact n e20_29 e20_2 e20_8
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e31_44 e31_12
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f2 e32_2 e32_31
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f2 e43_27 e43_2
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f2 e20_29 e20_2
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_6 e10_8 e10_37
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f1 e43_27 e43_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e22_31 e22_9
  obtain rfl:=f1 e41_22 e41_12
  obtain rfl:=f2 e4_22 e4_43
  exact n e7_15 e7_41 e7_4
  rcases g2 e11_17 with rfl|rfl
  rcases g0 e7_11 with rfl|rfl
  obtain rfl:=f0 e15_7 e15_24
  rcases g1 e4_7 with rfl|rfl
  rcases g1 e41_7 with rfl|rfl
  rcases g0 e43_4 with rfl|rfl
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f0 e39_43 e39_13
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f1 e46_18 e46_16
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e21_40 e21_46
  obtain rfl:=f1 e36_40 e36_33
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e22_4 e22_9
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f2 e12_41 e12_26
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  exact n e36_40 e36_38 e36_1
  rcases g2 e8_44 with rfl|rfl
  obtain rfl:=f1 e10_8 e10_37
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e22_4 e22_9
  exact n e31_32 e31_22 e31_12
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  obtain rfl:=f1 e37_39 e37_34
  rcases g1 e10_37 with rfl|rfl
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f2 e35_27 e35_6
  obtain rfl:=f0 e29_43 e29_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e20_8 e20_2
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  exact n e6_20 e6_35 e6_10
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f2 e46_18 e46_30
  obtain rfl:=f0 e29_43 e29_35
  rcases g0 e37_39 with rfl|rfl
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_37
  obtain rfl:=f1 e21_40 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e34_33 e34_30
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f0 e21_40 e21_46
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f2 e8_44 e8_32
  obtain rfl:=f0 e10_37 e10_8
  obtain rfl:=f1 e20_2 e20_8
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f1 e20_29 e20_2
  obtain rfl:=f0 e6_20 e6_35
  obtain rfl:=f2 e8_44 e8_20
  exact n e10_6 e10_37 e10_8
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e34_16 e34_30
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_34
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f0 e10_37 e10_40
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f1 e45_44 e45_12
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e33_10 e33_26
  exact n e34_16 e34_6 e34_33
  obtain rfl:=f0 e34_30 e34_37
  obtain rfl:=f1 e6_34 e6_35
  obtain rfl:=f0 e10_6 e10_37
  obtain rfl:=f1 e16_34 e16_46
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  rcases g2 e9_43 with rfl|rfl
  rcases g2 e2_43 with rfl|rfl
  rcases g0 e20_2 with rfl|rfl
  obtain rfl:=f0 e29_20 e29_43
  rcases g1 e6_20 with rfl|rfl
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_4 e22_3
  rcases g1 e8_20 with rfl|rfl
  rcases g2 e31_22 with rfl|rfl
  rcases g2 e27_13 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f2 e26_33 e26_16
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_46
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_16
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f1 e22_4 e22_3
  rcases g1 e8_20 with rfl|rfl
  rcases g1 e31_22 with rfl|rfl
  rcases g2 e27_13 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f1 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_33
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_34
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f1 e10_6 e10_8
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e34_6 e34_30
  obtain rfl:=f2 e46_18 e46_30
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_34
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_20
  obtain rfl:=f1 e31_44 e31_12
  exact n e32_2 e32_31 e32_8
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f1 e40_21 e40_36
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_1 e26_12
  obtain rfl:=f1 e35_29 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f1 e46_18 e46_16
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e21_40 e21_46
  obtain rfl:=f1 e36_40 e36_33
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  exact n e31_44 e31_32 e31_12
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_20
  obtain rfl:=f1 e31_44 e31_12
  exact n e32_2 e32_31 e32_8
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f2 e12_41 e12_26
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e8_44 e8_20
  obtain rfl:=f1 e31_44 e31_12
  exact n e32_2 e32_31 e32_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_44 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e21_38 e21_45
  exact n e40_21 e40_10 e40_36
  rcases g2 e8_20 with rfl|rfl
  rcases g2 e6_20 with rfl|rfl
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e35_6 with rfl|rfl
  obtain rfl:=f0 e29_35 e29_20
  rcases g0 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_4 e22_3
  rcases g2 e31_22 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f1 e22_4 e22_3
  rcases g1 e31_22 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f1 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_44 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_26
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_33
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  exact n e16_45 e16_46 e16_34
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_33
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e34_6 e34_30
  obtain rfl:=f2 e46_18 e46_30
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_34
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  exact n e44_8 e44_45 e44_40
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f1 e40_21 e40_36
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_1 e26_12
  obtain rfl:=f2 e10_8 e10_6
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e34_33 e34_6
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e32_2 e32_8
  rcases g1 e44_8 with rfl|rfl
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f1 e45_44 e45_12
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e10_33 e10_8
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f1 e40_44 e40_10
  obtain rfl:=f2 e1_11 e1_26
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f0 e34_33 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f1 e6_10 e6_20
  obtain rfl:=f0 e34_6 e34_33
  obtain rfl:=f2 e16_34 e16_45
  obtain rfl:=f1 e30_34 e30_13
  exact n e46_18 e46_30 e46_16
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e1_11 e1_26
  rcases g2 e6_20 with rfl|rfl
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_8
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_34 e33_10
  obtain rfl:=f1 e26_33 e26_16
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_46 e21_38
  obtain rfl:=f2 e32_9 e32_2
  rcases g1 e20_2 with rfl|rfl
  obtain rfl:=f1 e8_20 e8_32
  obtain rfl:=f1 e29_20 e29_43
  rcases g0 e6_20 with rfl|rfl
  rcases g1 e44_8 with rfl|rfl
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f1 e45_44 e45_12
  rcases g1 e16_45 with rfl|rfl
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e40_44 e40_36
  exact n e10_33 e10_6 e10_40
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f2 e10_33 e10_6
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f0 e10_8 e10_6
  obtain rfl:=f0 e35_29 e35_6
  obtain rfl:=f1 e30_35 e30_13
  obtain rfl:=f0 e34_30 e34_6
  obtain rfl:=f2 e46_18 e46_30
  obtain rfl:=f1 e16_34 e16_46
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  rcases g2 e31_32 with rfl|rfl
  rcases g2 e8_20 with rfl|rfl
  rcases g2 e6_20 with rfl|rfl
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e35_6 with rfl|rfl
  obtain rfl:=f0 e29_35 e29_20
  rcases g0 e3_29 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e34_6 e34_30
  obtain rfl:=f2 e46_18 e46_30
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_34
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  exact n e44_8 e44_45 e44_40
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f1 e40_21 e40_36
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_1 e26_12
  obtain rfl:=f2 e10_8 e10_6
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e34_33 e34_6
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e44_31 e44_8
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e1_11 e1_26
  rcases g2 e6_20 with rfl|rfl
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_8
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_34 e33_10
  obtain rfl:=f1 e26_33 e26_16
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_46 e21_38
  obtain rfl:=f2 e12_41 e12_31
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e1_11 e1_26
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f1 e6_10 e6_20
  obtain rfl:=f2 e33_10 e33_26
  exact n e34_16 e34_6 e34_33
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e6_34 e6_20
  exact n e10_40 e10_6 e10_33
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e26_1 e26_12
  exact n e33_26 e33_10 e33_36
  obtain rfl:=f0 e33_34 e33_10
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_46 e21_38
  obtain rfl:=f2 e22_4 e22_9
  rcases g1 e32_9 with rfl|rfl
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f2 e12_41 e12_31
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e1_11 e1_26
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e20_6 e20_2
  obtain rfl:=f1 e8_32 e8_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f2 e10_33 e10_6
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_36 e40_10
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e35_29 e35_6
  exact n e30_35 e30_34 e30_13
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f1 e8_32 e8_44
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_8
  obtain rfl:=f1 e33_26 e33_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  obtain rfl:=f2 e35_30 e35_29
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f2 e20_6 e20_2
  obtain rfl:=f1 e8_32 e8_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_34 e33_10
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_46 e21_38
  obtain rfl:=f0 e29_3 e29_43
  obtain rfl:=f2 e20_29 e20_2
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e8_32 e8_20
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e33_34 e33_10
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_46 e21_38
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  rcases g1 e35_29 with rfl|rfl
  obtain rfl:=f1 e30_35 e30_13
  obtain rfl:=f2 e46_18 e46_30
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  rcases g2 e8_32 with rfl|rfl
  obtain rfl:=f2 e20_8 e20_29
  obtain rfl:=f1 e6_35 e6_20
  obtain rfl:=f2 e10_8 e10_6
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f2 e44_45 e44_8
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_8
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f0 e21_45 e21_46
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e34_16 e34_30
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e6_35 e6_34
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e40_21 e40_36
  exact n e10_33 e10_6 e10_40
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e20_8 e20_29
  obtain rfl:=f1 e6_35 e6_20
  obtain rfl:=f2 e10_8 e10_6
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_12 e26_1
  exact n e33_26 e33_36 e33_10
  rcases g1 e20_29 with rfl|rfl
  obtain rfl:=f1 e6_20 e6_35
  obtain rfl:=f1 e8_20 e8_32
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  rcases g0 e16_45 with rfl|rfl
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_12 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e34_16 e34_6
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f2 e10_33 e10_6
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_36 e40_10
  obtain rfl:=f0 e26_16 e26_12
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e44_45 e44_8
  obtain rfl:=f0 e40_21 e40_44
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e33_26 e33_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f0 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e30_34 e30_46 e30_13
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e6_10 e6_20
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f1 e36_33 e36_38
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e6_34 e6_20
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_31 e44_40
  exact n e8_10 e8_44 e8_20
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_38 e36_33
  obtain rfl:=f1 e40_36 e40_21
  exact n e10_6 e10_40 e10_33
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e26_1 e26_12
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_12
  rcases g2 e30_13 with rfl|rfl
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  rcases g1 e16_26 with rfl|rfl
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_33 e10_8 e10_40
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e44_45 e44_40
  exact n e8_44 e8_10 e8_20
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e8_10 e8_20
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_12
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f2 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e34_33 e34_30
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_33 e10_8 e10_40
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f0 e34_30 e34_33
  obtain rfl:=f1 e6_34 e6_20
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f1 e16_34 e16_46
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  obtain rfl:=f0 e29_3 e29_43
  rcases g0 e20_29 with rfl|rfl
  obtain rfl:=f0 e8_20 e8_32
  rcases g1 e6_20 with rfl|rfl
  rcases g2 e30_13 with rfl|rfl
  rcases g2 e31_22 with rfl|rfl
  rcases g2 e27_13 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f2 e34_6 e34_30
  obtain rfl:=f2 e46_18 e46_30
  rcases t v36 with rfl|rfl|rfl
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_34
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  exact n e44_8 e44_45 e44_40
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f1 e40_21 e40_36
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_1 e26_12
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f1 e35_29 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_40
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f1 e36_33 e36_38
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  obtain rfl:=f2 e36_40 e36_38
  obtain rfl:=f1 e1_11 e1_36
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  exact n e45_16 e45_12 e45_21
  rcases g0 e35_29 with rfl|rfl
  obtain rfl:=f0 e6_35 e6_20
  rcases g2 e8_20 with rfl|rfl
  rcases g2 e31_22 with rfl|rfl
  rcases g0 e1_11 with rfl|rfl
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_31 e12_26
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e33_10 e33_34
  exact n e36_33 e36_1 e36_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e10_6 e10_40
  exact n e33_36 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_16
  exact n e21_45 e21_46 e21_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_8 e44_45
  rcases g0 e10_6 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_16 e45_44
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e34_6 e34_16
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e33_34 e33_10
  exact n e36_33 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e10_6 e10_40
  exact n e33_36 e33_34 e33_10
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e44_8 e44_31
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f1 e36_40 e36_33
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f2 e10_6 e10_8
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_33 e36_38
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_26
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e6_10 e6_20
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f1 e36_33 e36_38
  exact n e1_11 e1_36 e1_26
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f1 e6_34 e6_20
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_31 e44_40
  exact n e8_10 e8_44 e8_20
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_12 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_38 e36_33
  obtain rfl:=f1 e40_36 e40_21
  exact n e10_6 e10_40 e10_33
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e26_1 e26_12
  rcases g0 e16_26 with rfl|rfl
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_12
  rcases g2 e30_13 with rfl|rfl
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  rcases g1 e16_26 with rfl|rfl
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_33 e10_8 e10_40
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e44_45 e44_40
  exact n e8_44 e8_10 e8_20
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e8_10 e8_20
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_12
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_34 e16_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f2 e46_18 e46_30
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e34_33 e34_30
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_33 e10_8 e10_40
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_33 e10_40
  obtain rfl:=f0 e34_30 e34_33
  obtain rfl:=f1 e6_34 e6_20
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f1 e16_34 e16_46
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  obtain rfl:=f1 e1_11 e1_41
  obtain rfl:=f1 e22_4 e22_41
  rcases g1 e9_22 with rfl|rfl
  rcases g2 e12_41 with rfl|rfl
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f1 e32_9 e32_31
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e33_10 e33_26
  rcases g0 e6_10 with rfl|rfl
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f1 e43_4 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e43_4 e43_27
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_6
  exact n e29_35 e29_20 e29_43
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e45_12 e45_44
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f2 e45_12 e45_44
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_4 e43_27 e43_29
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e44_8 e44_45
  exact n e31_44 e31_12 e31_32
  obtain rfl:=f1 e32_9 e32_8
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f1 e43_4 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  rcases g2 e16_45 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e40_21 e40_36
  exact n e10_33 e10_40 e10_6
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e43_4 e43_27
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_6
  exact n e29_35 e29_20 e29_43
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_4 e43_27 e43_29
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e44_8 e44_40
  exact n e31_44 e31_12 e31_32
  obtain rfl:=f1 e32_9 e32_8
  rcases t v34 with rfl|rfl|rfl
  obtain rfl:=f1 e30_34 e30_13
  rcases g1 e2_32 with rfl|rfl
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f2 e6_34 e6_20
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_2 e43_27 e43_29
  obtain rfl:=f1 e43_4 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f1 e6_34 e6_35
  obtain rfl:=f0 e20_6 e20_2
  exact n e29_20 e29_43 e29_35
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e26_16 e26_1
  exact n e33_36 e33_34 e33_26
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e10_33 e10_8
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f1 e43_4 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f1 e2_20 e2_32
  obtain rfl:=f2 e29_20 e29_35
  exact n e43_4 e43_2 e43_29
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f0 e39_43 e39_13
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f0 e30_35 e30_13
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  rcases g1 e21_38 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_36
  obtain rfl:=f2 e10_33 e10_40
  obtain rfl:=f0 e6_35 e6_10
  obtain rfl:=f1 e20_6 e20_29
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e12_45 e12_26
  exact n e31_12 e31_22 e31_44
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_26
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  obtain rfl:=f0 e44_45 e44_31
  obtain rfl:=f1 e40_44 e40_21
  obtain rfl:=f2 e10_33 e10_40
  obtain rfl:=f0 e6_35 e6_10
  obtain rfl:=f1 e8_44 e8_10
  exact n e20_6 e20_8 e20_29
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f1 e20_6 e20_29
  obtain rfl:=f0 e8_20 e8_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e12_45 e12_41
  exact n e31_12 e31_22 e31_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_8 e44_45 e44_31
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f1 e32_31 e32_9
  exact n e8_10 e8_32 e8_44
  obtain rfl:=f0 e29_43 e29_3
  rcases g2 e32_9 with rfl|rfl
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f1 e20_29 e20_2
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f2 e8_32 e8_20
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f2 e37_39 e37_10
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f1 e44_40 e44_8
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e34_33 e34_37
  obtain rfl:=f0 e45_44 e45_21
  exact n e16_45 e16_34 e16_26
  obtain rfl:=f0 e10_33 e10_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_33 e34_6
  obtain rfl:=f1 e35_27 e35_6
  exact n e30_34 e30_35 e30_13
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e12_26 e12_31
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f1 e35_27 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  exact n e44_45 e44_40 e44_8
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e35_27 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f2 e37_39 e37_10
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e34_16 e34_37
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  exact n e35_27 e35_30 e35_6
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f0 e21_46 e21_40
  exact n e45_21 e45_12 e45_16
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f1 e37_39 e37_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e12_45 e12_41
  exact n e31_12 e31_22 e31_44
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  exact n e36_40 e36_1 e36_38
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f2 e34_30 e34_37
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_8 e44_45 e44_31
  obtain rfl:=f1 e43_15 e43_4
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f0 e39_43 e39_13
  rcases g2 e22_4 with rfl|rfl
  obtain rfl:=f2 e9_22 e9_43
  obtain rfl:=f2 e41_22 e41_7
  obtain rfl:=f1 e1_11 e1_41
  rcases t v6 with rfl|rfl|rfl
  rcases g0 e31_22 with rfl|rfl
  obtain rfl:=f0 e12_31 e12_41
  obtain rfl:=f2 e26_12 e26_1
  obtain rfl:=f0 e32_31 e32_9
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f2 e8_32 e8_20
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f0 e40_10 e40_36
  exact n e44_40 e44_31 e44_8
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e44_40 e44_31
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_44 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_6 e34_33 e34_16
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e44_40 e44_31
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e20_6 e20_8
  obtain rfl:=f0 e32_8 e32_9
  exact n e2_32 e2_43 e2_20
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f2 e35_27 e35_6
  obtain rfl:=f0 e29_43 e29_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e32_2 e32_9
  obtain rfl:=f0 e8_32 e8_20
  obtain rfl:=f2 e10_8 e10_6
  obtain rfl:=f2 e31_22 e31_32
  obtain rfl:=f1 e44_8 e44_31
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_44 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e30_46 e30_13
  exact n e34_30 e34_6 e34_16
  obtain rfl:=f1 e35_27 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  rcases g1 e16_34 with rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_6
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e44_40 e44_45
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e31_12 e31_44
  exact n e32_8 e32_31 e32_9
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f1 e12_26 e12_41
  obtain rfl:=f2 e31_22 e31_12
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_36 e40_21
  exact n e44_45 e44_40 e44_31
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f0 e30_35 e30_13
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_31 e32_8
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  exact n e31_44 e31_22 e31_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_31 e32_8
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_31 e32_8
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f1 e20_6 e20_29
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f0 e8_20 e8_10
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f0 e29_43 e29_3
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v26 with rfl|rfl|rfl
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  exact n e31_44 e31_22 e31_12
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f1 e1_11 e1_26
  obtain rfl:=f0 e16_34 e16_26
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f1 e10_33 e10_37
  obtain rfl:=f0 e40_10 e40_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f0 e12_45 e12_26
  obtain rfl:=f2 e31_12 e31_22
  exact n e44_40 e44_45 e44_31
  obtain rfl:=f1 e37_39 e37_34
  rcases g1 e10_37 with rfl|rfl
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e40_10 e40_44
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f0 e26_33 e26_12
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  rcases g2 e8_10 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_34
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e16_46 e16_34
  obtain rfl:=f1 e45_16 e45_21
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_38
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e20_29 e20_8
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  rcases g2 e16_34 with rfl|rfl
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e1_11 e1_26
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e26_16 e26_1
  exact n e33_26 e33_36 e33_10
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f2 e46_18 e46_30
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e40_10 e40_44
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f2 e33_10 e33_26
  exact n e34_16 e34_6 e34_33
  obtain rfl:=f0 e6_10 e6_35
  obtain rfl:=f2 e34_6 e34_30
  exact n e37_39 e37_10 e37_34
  rcases g2 e21_46 with rfl|rfl
  obtain rfl:=f1 e40_21 e40_10
  rcases g2 e8_10 with rfl|rfl
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f0 e31_22 e31_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e20_29 e20_8
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e31_22 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f1 e45_21 e45_44
  obtain rfl:=f2 e12_31 e12_45
  obtain rfl:=f0 e16_45 e16_46
  obtain rfl:=f1 e26_16 e26_12
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f2 e36_33 e36_40
  exact n e1_11 e1_26 e1_36
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e40_21 e40_10
  obtain rfl:=f1 e36_40 e36_38
  obtain rfl:=f2 e1_11 e1_36
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e34_33 e34_30
  obtain rfl:=f0 e41_7 e41_1
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e16_26 e16_34
  exact n e45_16 e45_21 e45_12
  rcases g0 e1_11 with rfl|rfl
  obtain rfl:=f0 e41_1 e41_7
  rcases g2 e4_7 with rfl|rfl
  rcases g0 e43_4 with rfl|rfl
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f0 e39_43 e39_13
  rcases g2 e30_13 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e10_40 e10_37
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e33_10 e33_36
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e16_34 e16_26
  exact n e45_16 e45_12 e45_21
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e33_10 e33_34
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f1 e22_4 e22_9
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e44_8 e44_31
  obtain rfl:=f1 e45_44 e45_16
  exact n e12_26 e12_45 e12_31
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_26 e12_45
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f1 e37_39 e37_34
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f1 e16_45 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e10_37 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_1 e26_12
  obtain rfl:=f1 e12_41 e12_45
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f2 e10_8 e10_37
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e44_8 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e20_8 e20_2
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  exact n e6_20 e6_35 e6_34
  obtain rfl:=f0 e10_37 e10_8
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f2 e46_18 e46_30
  obtain rfl:=f0 e29_43 e29_35
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e26_33 e26_1
  obtain rfl:=f2 e34_33 e34_30
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e10_33 e10_37
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e21_38 e21_46
  obtain rfl:=f1 e40_21 e40_10
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e20_29 e20_8
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  exact n e2_32 e2_43 e2_20
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e21_40 e21_46
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e21_40 e21_46
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  rcases g1 e2_43 with rfl|rfl
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f2 e8_44 e8_32
  obtain rfl:=f0 e10_33 e10_8
  obtain rfl:=f1 e20_2 e20_8
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f1 e20_29 e20_2
  obtain rfl:=f0 e6_20 e6_35
  obtain rfl:=f2 e8_44 e8_20
  exact n e10_6 e10_33 e10_8
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_21 e45_12
  exact n e16_26 e16_45 e16_46
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f1 e31_44 e31_32
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e45_44 e45_12
  exact n e16_26 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f0 e34_30 e34_33
  obtain rfl:=f1 e6_34 e6_35
  obtain rfl:=f0 e10_6 e10_33
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  exact n e44_45 e44_8 e44_40
  rcases g2 e9_43 with rfl|rfl
  rcases g2 e2_43 with rfl|rfl
  rcases g0 e12_41 with rfl|rfl
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f1 e30_34 e30_13
  exact n e35_29 e35_30 e35_6
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_45
  exact n e31_44 e31_12 e31_32
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  rcases g1 e6_20 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_45
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f1 e35_29 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f0 e33_34 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e40_21 e40_36
  exact n e10_33 e10_40 e10_6
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e16_34 e16_46
  exact n e26_16 e26_1 e26_33
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f2 e20_2 e20_6
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  exact n e31_44 e31_12 e31_32
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f1 e35_29 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f2 e26_16 e26_1
  exact n e33_36 e33_34 e33_26
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f0 e26_1 e26_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_33
  obtain rfl:=f2 e40_21 e40_10
  exact n e44_8 e44_45 e44_40
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e44_45 e44_8
  exact n e31_44 e31_32 e31_12
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f2 e20_2 e20_6
  exact n e8_10 e8_44 e8_20
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e35_29 e35_6
  exact n e30_34 e30_35 e30_13
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e44_40 e44_8
  exact n e31_44 e31_32 e31_12
  obtain rfl:=f2 e32_9 e32_2
  rcases g2 e31_32 with rfl|rfl
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e30_46 e30_13
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_30 e34_33 e34_16
  obtain rfl:=f0 e26_1 e26_12
  obtain rfl:=f1 e33_26 e33_36
  obtain rfl:=f2 e34_30 e34_33
  exact n e16_26 e16_46 e16_34
  obtain rfl:=f2 e44_31 e44_40
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e45_16 e45_44
  exact n e12_31 e12_45 e12_26
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f1 e29_20 e29_43
  exact n e35_30 e35_29 e35_6
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e20_8 e20_2
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e6_10 e6_20
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_44 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f0 e26_1 e26_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  obtain rfl:=f2 e35_30 e35_29
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e20_6 e20_2
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e44_31 e44_40
  exact n e8_44 e8_10 e8_20
  obtain rfl:=f0 e29_3 e29_43
  obtain rfl:=f2 e20_29 e20_2
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e44_31 e44_40
  exact n e8_44 e8_10 e8_20
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  exact n e44_45 e44_31 e44_40
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f1 e29_20 e29_43
  exact n e35_30 e35_29 e35_6
  obtain rfl:=f2 e22_4 e22_9
  rcases g1 e32_9 with rfl|rfl
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f2 e12_41 e12_31
  obtain rfl:=f0 e26_1 e26_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  obtain rfl:=f2 e35_30 e35_29
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e20_6 e20_2
  exact n e8_32 e8_10 e8_20
  obtain rfl:=f0 e29_3 e29_43
  obtain rfl:=f2 e20_29 e20_2
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e8_32 e8_20
  exact n e10_6 e10_8 e10_33
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  exact n e44_45 e44_31 e44_40
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f1 e29_20 e29_43
  exact n e35_30 e35_29 e35_6
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e46_18 e46_16
  rcases g1 e45_16 with rfl|rfl
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e20_8 e20_29
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e20_8 e20_29
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e6_10 e6_20
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e35_30 e35_29
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_16
  obtain rfl:=f0 e29_3 e29_43
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  exact n e35_29 e35_30 e35_6
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  exact n e35_29 e35_30 e35_6
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f0 e26_1 e26_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e16_26 e16_45
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  rcases g1 e6_34 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e44_45 e44_40
  exact n e8_44 e8_10 e8_32
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e8_20 e8_32
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e40_21 e40_10
  exact n e44_8 e44_45 e44_40
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  exact n e35_29 e35_30 e35_6
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_32
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f2 e22_41 e22_4
  rcases g1 e43_4 with rfl|rfl
  obtain rfl:=f1 e9_43 e9_22
  obtain rfl:=f1 e27_43 e27_13
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f0 e8_44 e8_32
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e46_18 e46_16
  rcases g1 e45_16 with rfl|rfl
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e31_44 e31_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f1 e2_43 e2_32
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e20_8 e20_2
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e32_31 e32_9
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f1 e2_43 e2_32
  obtain rfl:=f0 e8_44 e8_32
  obtain rfl:=f2 e20_8 e20_2
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e6_10 e6_20
  obtain rfl:=f2 e34_6 e34_16
  obtain rfl:=f0 e33_10 e33_34
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e35_30 e35_27
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_16
  rcases g2 e3_22 with rfl|rfl
  obtain rfl:=f1 e29_3 e29_43
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f2 e26_16 e26_1
  obtain rfl:=f1 e12_41 e12_26
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e45_16 e45_12
  obtain rfl:=f1 e44_31 e44_45
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_29 e20_8
  obtain rfl:=f1 e32_31 e32_8
  exact n e2_20 e2_32 e2_43
  obtain rfl:=f0 e33_10 e33_26
  obtain rfl:=f2 e36_33 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f0 e40_10 e40_36
  exact n e21_40 e21_38 e21_45
  obtain rfl:=f0 e40_44 e40_10
  obtain rfl:=f1 e21_40 e21_45
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f2 e46_18 e46_16
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e21_40 e21_46
  obtain rfl:=f2 e36_40 e36_1
  exact n e38_11 e38_21 e38_36
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_41 e12_45
  obtain rfl:=f0 e31_12 e31_22
  exact n e44_31 e44_40 e44_45
  obtain rfl:=f0 e36_1 e36_40
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f2 e20_8 e20_29
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f0 e34_16 e34_33
  exact n e6_34 e6_10 e6_20
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_41 e12_45
  exact n e31_44 e31_12 e31_22
  obtain rfl:=f0 e20_29 e20_8
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f0 e44_31 e44_8
  obtain rfl:=f2 e45_44 e45_16
  exact n e12_41 e12_31 e12_45
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e35_30 e35_29
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f0 e21_46 e21_40
  obtain rfl:=f1 e44_8 e44_40
  exact n e45_21 e45_44 e45_16
  obtain rfl:=f0 e29_3 e29_43
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e36_40 e36_1
  obtain rfl:=f1 e38_11 e38_36
  obtain rfl:=f2 e21_40 e21_38
  obtain rfl:=f0 e45_12 e45_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e33_26 e33_36
  exact n e34_30 e34_33 e34_16
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f2 e21_45 e21_40
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_45 e16_46
  obtain rfl:=f0 e26_1 e26_16
  obtain rfl:=f0 e30_46 e30_13
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_29 e20_8 e20_6
  obtain rfl:=f0 e36_1 e36_40
  obtain rfl:=f1 e44_31 e44_40
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e33_36 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f2 e20_29 e20_6
  exact n e8_10 e8_44 e8_20
  obtain rfl:=f1 e35_29 e35_6
  obtain rfl:=f0 e30_35 e30_13
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e33_36 e33_34
  obtain rfl:=f0 e26_1 e26_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e26_1 e26_12
  rcases t v34 with rfl|rfl|rfl
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f2 e35_29 e35_30
  obtain rfl:=f2 e46_18 e46_30
  obtain rfl:=f1 e6_34 e6_35
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e8_44 e8_20
  exact n e10_8 e10_6 e10_40
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e36_1 e36_33
  obtain rfl:=f1 e46_18 e46_16
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_33
  obtain rfl:=f2 e40_36 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e45_44 e45_12
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f2 e20_29 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e21_45 e21_46
  exact n e40_36 e40_44 e40_21
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e38_11 e38_21
  obtain rfl:=f0 e36_1 e36_38
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_29 e20_6 e20_8
  rcases g2 e30_13 with rfl|rfl
  rcases g2 e27_13 with rfl|rfl
  rcases g0 e43_27 with rfl|rfl
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f0 e39_43 e39_13
  rcases g1 e9_43 with rfl|rfl
  rcases g0 e34_30 with rfl|rfl
  obtain rfl:=f2 e37_39 e37_34
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_45 e44_40
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e32_9 e32_8
  exact n e2_20 e2_43 e2_32
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_37
  obtain rfl:=f2 e44_8 e44_45
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e32_9 e32_8
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f2 e6_10 e6_34
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e44_31 e44_45
  obtain rfl:=f0 e2_43 e2_32
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_37
  obtain rfl:=f2 e20_2 e20_8
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f1 e37_39 e37_34
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_37
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f2 e22_4 e22_41
  exact n e31_12 e31_44 e31_22
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f2 e8_44 e8_32
  obtain rfl:=f0 e10_33 e10_8
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f0 e10_37 e10_40
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e35_27 e35_6
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e29_43 e29_35
  obtain rfl:=f2 e20_29 e20_6
  obtain rfl:=f0 e2_43 e2_20
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f2 e32_2 e32_8
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  exact n e31_44 e31_12 e31_32
  obtain rfl:=f1 e22_4 e22_9
  obtain rfl:=f0 e41_22 e41_1
  rcases g2 e32_9 with rfl|rfl
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f0 e26_12 e26_1
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f2 e8_32 e8_20
  obtain rfl:=f1 e10_6 e10_8
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f0 e20_6 e20_2
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e44_45 e44_31
  obtain rfl:=f0 e36_38 e36_1
  exact n e40_36 e40_44 e40_21
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_43
  obtain rfl:=f1 e35_27 e35_29
  rcases t v16 with rfl|rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_32 e8_44
  rcases g0 e10_8 with rfl|rfl
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e37_39 e37_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e6_35 e6_34
  obtain rfl:=f2 e10_6 e10_37
  obtain rfl:=f1 e20_6 e20_29
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e8_20 e8_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e44_8 e44_40
  exact n e45_21 e45_16 e45_44
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f2 e37_39 e37_34
  obtain rfl:=f1 e46_18 e46_16
  rcases g1 e21_46 with rfl|rfl
  obtain rfl:=f1 e45_21 e45_16
  obtain rfl:=f2 e12_41 e12_45
  obtain rfl:=f0 e31_22 e31_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f1 e10_8 e10_37
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f0 e10_40 e10_37
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f0 e44_40 e44_8
  obtain rfl:=f1 e45_44 e45_16
  obtain rfl:=f2 e12_41 e12_45
  exact n e31_44 e31_22 e31_12
  obtain rfl:=f0 e29_43 e29_3
  rcases g0 e12_41 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e21_45 e21_40
  exact n e46_18 e46_16 e46_21
  obtain rfl:=f0 e31_22 e31_12
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f1 e40_21 e40_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e16_45 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_29 e20_6 e20_8
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  rcases g2 e29_43 with rfl|rfl
  rcases g2 e2_43 with rfl|rfl
  rcases g2 e9_43 with rfl|rfl
  rcases g0 e3_29 with rfl|rfl
  obtain rfl:=f2 e22_9 e22_3
  rcases g2 e31_22 with rfl|rfl
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e45_21 e45_12
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f2 e40_21 e40_44
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_26 e16_46
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f1 e46_18 e46_21
  obtain rfl:=f2 e16_26 e16_46
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f2 e33_26 e33_34
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_2 e20_8 e20_6
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f2 e44_31 e44_40
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f1 e20_2 e20_6
  exact n e8_10 e8_20 e8_44
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f2 e32_2 e32_31
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f2 e44_40 e44_31
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f0 e36_40 e36_1
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f1 e20_2 e20_6
  exact n e8_10 e8_20 e8_32
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_40
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f1 e6_10 e6_20
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  exact n e45_44 e45_16 e45_12
  obtain rfl:=f1 e22_9 e22_3
  obtain rfl:=f0 e41_22 e41_1
  rcases g1 e31_22 with rfl|rfl
  rcases t v45 with rfl|rfl|rfl
  rcases g0 e16_45 with rfl|rfl
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_21
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f1 e34_30 e34_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e36_38 e36_1
  obtain rfl:=f1 e40_36 e40_21
  obtain rfl:=f2 e44_31 e44_40
  obtain rfl:=f2 e33_36 e33_34
  obtain rfl:=f0 e10_40 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e8_10 e8_44
  exact n e20_2 e20_8 e20_6
  obtain rfl:=f2 e44_31 e44_45
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_44
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_30 e34_33
  exact n e16_26 e16_45 e16_34
  obtain rfl:=f1 e34_30 e34_33
  rcases g1 e6_34 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e8_20 e8_44
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f0 e40_10 e40_44
  obtain rfl:=f2 e21_40 e21_45
  obtain rfl:=f1 e36_40 e36_1
  exact n e38_11 e38_36 e38_21
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e44_31 e44_45
  obtain rfl:=f1 e16_26 e16_45
  obtain rfl:=f2 e34_30 e34_16
  obtain rfl:=f1 e33_26 e33_34
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f2 e40_36 e40_44
  obtain rfl:=f0 e10_33 e10_40
  obtain rfl:=f1 e6_10 e6_34
  obtain rfl:=f2 e8_10 e8_44
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f1 e32_2 e32_31
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f1 e34_30 e34_6
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e40_10 e40_21
  exact n e44_45 e44_40 e44_8
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  obtain rfl:=f2 e21_45 e21_46
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  obtain rfl:=f0 e8_32 e8_10
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  exact n e44_8 e44_40 e44_31
  obtain rfl:=f2 e32_2 e32_9
  rcases g0 e3_29 with rfl|rfl
  rcases g1 e22_3 with rfl|rfl
  obtain rfl:=f1 e31_22 e31_32
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f2 e44_40 e44_31
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f0 e36_40 e36_1
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f1 e20_2 e20_6
  exact n e8_10 e8_20 e8_32
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_40
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f1 e6_10 e6_20
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  exact n e45_44 e45_16 e45_12
  rcases g2 e8_32 with rfl|rfl
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f2 e44_8 e44_31
  exact n e45_12 e45_21 e45_44
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f1 e34_30 e34_33
  exact n e16_26 e16_34 e16_46
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f2 e10_8 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f2 e44_8 e44_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_44
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f1 e10_8 e10_40
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e31_44 e31_22
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f2 e20_2 e20_8
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f2 e10_33 e10_8
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  rcases g0 e12_26 with rfl|rfl
  obtain rfl:=f0 e31_12 e31_22
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  exact n e40_36 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_36 e40_21
  exact n e44_45 e44_8 e44_40
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f1 e34_30 e34_33
  exact n e6_10 e6_34 e6_20
  obtain rfl:=f0 e22_9 e22_3
  obtain rfl:=f1 e31_22 e31_32
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f2 e44_40 e44_31
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_30 e34_16 e34_33
  obtain rfl:=f0 e36_40 e36_1
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e46_18 e46_16
  exact n e21_45 e21_40 e21_46
  obtain rfl:=f0 e10_40 e10_6
  obtain rfl:=f1 e20_2 e20_6
  exact n e8_10 e8_20 e8_32
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f1 e8_44 e8_32
  obtain rfl:=f0 e10_8 e10_40
  obtain rfl:=f2 e20_2 e20_8
  obtain rfl:=f1 e6_10 e6_20
  obtain rfl:=f2 e34_30 e34_6
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f1 e16_26 e16_34
  exact n e45_44 e45_16 e45_12
  obtain rfl:=f2 e20_29 e20_2
  rcases g2 e6_20 with rfl|rfl
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f2 e31_12 e31_44
  exact n e32_8 e32_2 e32_31
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_46
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e31_44 e31_32
  rcases g0 e12_31 with rfl|rfl
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e34_30 e34_6
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  exact n e32_8 e32_2 e32_31
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f2 e35_27 e35_29
  rcases g1 e20_29 with rfl|rfl
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f1 e6_20 e6_35
  obtain rfl:=f2 e34_30 e34_6
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e8_20 e8_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f2 e44_40 e44_8
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f1 e16_45 e16_34
  exact n e26_33 e26_16 e26_1
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e32_31 e32_2
  obtain rfl:=f1 e44_31 e44_40
  exact n e8_10 e8_44 e8_32
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f0 e44_31 e44_40
  exact n e45_44 e45_16 e45_12
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  rcases g2 e6_20 with rfl|rfl
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f2 e45_12 e45_21
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_20
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_36
  obtain rfl:=f1 e34_6 e34_33
  exact n e16_26 e16_34 e16_46
  obtain rfl:=f0 e45_21 e45_12
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_36
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e10_6 e10_40
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_10
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f1 e44_8 e44_40
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f1 e34_6 e34_33
  obtain rfl:=f2 e16_26 e16_34
  obtain rfl:=f0 e45_12 e45_16
  obtain rfl:=f1 e46_18 e46_16
  exact n e21_45 e21_46 e21_40
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f1 e21_45 e21_40
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e33_26 e33_10
  exact n e34_6 e34_16 e34_33
  obtain rfl:=f2 e34_30 e34_6
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_20
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f1 e8_10 e8_20
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f2 e35_30 e35_27
  rcases g1 e43_27 with rfl|rfl
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f1 e39_43 e39_13
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  rcases g1 e40_36 with rfl|rfl
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f2 e31_12 e31_44
  rcases g0 e2_43 with rfl|rfl
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f2 e8_32 e8_44
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e20_2 e20_8
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e20_29 e20_2
  obtain rfl:=f1 e6_20 e6_35
  obtain rfl:=f2 e8_20 e8_44
  exact n e10_33 e10_6 e10_8
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e6_10 e6_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f0 e45_44 e45_12
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e21_45 e21_38
  exact n e46_18 e46_21 e46_16
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f0 e37_39 e37_34
  obtain rfl:=f2 e10_37 e10_33
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e22_41 e22_4
  exact n e31_44 e31_12 e31_22
  obtain rfl:=f1 e34_30 e34_33
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  rcases t v21 with rfl|rfl|rfl
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e31_44 e31_32
  exact n e12_31 e12_26 e12_45
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e31_12 e31_32
  exact n e44_8 e44_31 e44_45
  obtain rfl:=f1 e38_11 e38_21
  obtain rfl:=f0 e40_10 e40_21
  exact n e36_40 e36_38 e36_1
  rcases g2 e6_35 with rfl|rfl
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_26
  obtain rfl:=f1 e21_45 e21_38
  exact n e46_18 e46_21 e46_16
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e10_6 e10_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_26 e12_31
  obtain rfl:=f1 e22_9 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e44_8 e44_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f2 e10_6 e10_8
  obtain rfl:=f0 e40_36 e40_10
  exact n e44_40 e44_8 e44_45
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e22_9 e22_41
  exact n e31_12 e31_32 e31_22
  obtain rfl:=f2 e10_6 e10_33
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f2 e34_6 e34_33
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e9_32 e9_43
  exact n e22_41 e22_9 e22_31
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e34_6 e34_33
  rcases g1 e40_10 with rfl|rfl
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e46_18 e46_21
  obtain rfl:=f0 e16_34 e16_46
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  exact n e20_6 e20_2 e20_8
  rcases t v45 with rfl|rfl|rfl
  obtain rfl:=f2 e16_45 e16_34
  obtain rfl:=f1 e21_45 e21_40
  exact n e46_18 e46_21 e46_16
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_45 e12_31
  obtain rfl:=f1 e22_9 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e22_9 e22_41
  exact n e31_12 e31_32 e31_22
  obtain rfl:=f2 e34_30 e34_6
  rcases t v40 with rfl|rfl|rfl
  obtain rfl:=f2 e10_40 e10_6
  obtain rfl:=f1 e36_40 e36_1
  obtain rfl:=f2 e38_11 e38_36
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e33_36 e33_10
  obtain rfl:=f1 e26_33 e26_1
  obtain rfl:=f0 e16_26 e16_34
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e9_32 e9_43
  exact n e22_9 e22_41 e22_31
  obtain rfl:=f0 e36_40 e36_1
  obtain rfl:=f1 e33_36 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  obtain rfl:=f2 e46_18 e46_16
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_44 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f0 e10_6 e10_40
  obtain rfl:=f1 e33_10 e33_34
  obtain rfl:=f0 e26_33 e26_1
  obtain rfl:=f1 e16_26 e16_34
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f1 e44_31 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f1 e32_31 e32_8
  exact n e2_20 e2_32 e2_43
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f0 e44_31 e44_40
  exact n e45_44 e45_16 e45_12
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e9_22 e9_43
  obtain rfl:=f1 e32_9 e32_31
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f2 e8_10 e8_32
  exact n e20_2 e20_6 e20_8
  obtain rfl:=f2 e46_18 e46_30
  rcases g2 e16_46 with rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  obtain rfl:=f2 e34_16 e34_30
  obtain rfl:=f0 e33_26 e33_34
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f2 e38_11 e38_36
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e40_44 e40_36
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f0 e37_10 e37_34
  obtain rfl:=f1 e39_37 e39_13
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f2 e35_6 e35_30
  obtain rfl:=f0 e29_20 e29_35
  obtain rfl:=f2 e43_29 e43_39
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f0 e12_26 e12_31
  obtain rfl:=f1 e22_9 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e4_22 e4_7
  rcases g1 e8_44 with rfl|rfl
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_34
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e6_10 e6_34
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f2 e35_6 e35_30
  obtain rfl:=f0 e29_20 e29_35
  obtain rfl:=f2 e43_29 e43_4
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e9_22 e9_43
  exact n e32_2 e32_9 e32_8
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e45_16 e45_44
  exact n e21_40 e21_45 e21_38
  obtain rfl:=f0 e26_16 e26_1
  rcases t v10 with rfl|rfl|rfl
  rcases g2 e41_1 with rfl|rfl
  rcases g0 e12_26 with rfl|rfl
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f2 e31_32 e31_12
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e4_22 e4_7
  obtain rfl:=f2 e9_32 e9_22
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f0 e20_6 e20_2
  exact n e29_20 e29_43 e29_35
  obtain rfl:=f2 e8_10 e8_32
  rcases t v29 with rfl|rfl|rfl
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f2 e35_29 e35_30
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f0 e20_29 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f0 e43_29 e43_2
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e9_43 e9_32
  exact n e22_41 e22_4 e22_9
  obtain rfl:=f0 e35_30 e35_29
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f0 e43_27 e43_29
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e9_43 e9_32
  exact n e22_41 e22_4 e22_9
  obtain rfl:=f1 e8_10 e8_32
  obtain rfl:=f0 e31_12 e31_32
  obtain rfl:=f2 e44_31 e44_8
  obtain rfl:=f0 e45_12 e45_44
  obtain rfl:=f1 e21_45 e21_46
  exact n e40_10 e40_21 e40_44
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  rcases t v29 with rfl|rfl|rfl
  obtain rfl:=f1 e20_29 e20_8
  obtain rfl:=f2 e35_29 e35_30
  exact n e6_10 e6_20 e6_35
  obtain rfl:=f0 e20_29 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f0 e43_29 e43_2
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e9_43 e9_32
  exact n e22_31 e22_4 e22_9
  obtain rfl:=f0 e35_30 e35_29
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f0 e43_27 e43_29
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e9_43 e9_32
  exact n e22_31 e22_4 e22_9
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_46
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f2 e22_31 e22_41
  obtain rfl:=f0 e9_32 e9_22
  rcases g1 e2_32 with rfl|rfl
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_2 e43_27 e43_29
  obtain rfl:=f1 e43_9 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e35_27 e35_30
  obtain rfl:=f1 e6_10 e6_35
  obtain rfl:=f0 e20_6 e20_2
  exact n e29_20 e29_43 e29_35
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  rcases g2 e4_7 with rfl|rfl
  obtain rfl:=f2 e43_4 e43_27
  obtain rfl:=f1 e29_35 e29_43
  obtain rfl:=f0 e20_29 e20_6
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f2 e8_20 e8_10
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e22_4 e22_9
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f0 e44_31 e44_8
  obtain rfl:=f2 e45_44 e45_16
  exact n e12_26 e12_31 e12_45
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e22_31 e22_4
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_2 e43_4 e43_29
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f2 e32_31 e32_2
  exact n e8_20 e8_10 e8_32
  obtain rfl:=f1 e32_31 e32_2
  obtain rfl:=f0 e43_4 e43_2
  exact n e9_43 e9_32 e9_22
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f2 e29_35 e29_20
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f0 e43_4 e43_29
  exact n e2_43 e2_20 e2_32
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e22_4 e22_31
  exact n e41_22 e41_12 e41_1
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_46
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e4_22 e4_7
  obtain rfl:=f2 e9_32 e9_22
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e20_8 e20_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_30 e35_29
  obtain rfl:=f2 e38_18 e38_11
  rcases g0 e46_18 with rfl|rfl
  obtain rfl:=f0 e21_46 e21_38
  obtain rfl:=f0 e30_46 e30_13
  rcases t v33 with rfl|rfl|rfl
  obtain rfl:=f1 e36_33 e36_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f1 e10_33 e10_40
  rcases t v43 with rfl|rfl|rfl
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e35_30 e35_27
  obtain rfl:=f0 e6_10 e6_35
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f1 e9_43 e9_32
  obtain rfl:=f0 e16_46 e16_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e22_31 e22_9
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e41_12 e41_22
  exact n e1_41 e1_11 e1_26
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f0 e4_43 e4_7
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e41_12 e41_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e44_31 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f0 e9_43 e9_22
  exact n e32_9 e32_31 e32_8
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f0 e41_12 e41_7
  exact n e1_41 e1_11 e1_26
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_30 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e9_32 e9_43
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f2 e26_33 e26_12
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_9 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_40
  exact n e45_21 e45_44 e45_12
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f0 e16_46 e16_45
  obtain rfl:=f0 e31_44 e31_32
  obtain rfl:=f1 e12_31 e12_45
  obtain rfl:=f2 e26_16 e26_12
  obtain rfl:=f0 e1_11 e1_26
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e22_31 e22_41
  exact n e4_7 e4_22 e4_43
  obtain rfl:=f2 e34_30 e34_33
  obtain rfl:=f0 e36_33 e36_38
  obtain rfl:=f2 e1_36 e1_11
  obtain rfl:=f0 e16_46 e16_34
  exact n e26_16 e26_33 e26_1
  obtain rfl:=f1 e34_30 e34_33
  rcases t v8 with rfl|rfl|rfl
  obtain rfl:=f1 e10_8 e10_33
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_21 e45_44
  obtain rfl:=f0 e16_34 e16_45
  obtain rfl:=f1 e26_16 e26_33
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  rcases t v4 with rfl|rfl|rfl
  obtain rfl:=f2 e7_4 e7_11
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_7
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_30 e35_27 e35_29
  obtain rfl:=f0 e7_11 e7_4
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f0 e43_15 e43_4
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_30 e35_27 e35_29
  obtain rfl:=f0 e10_8 e10_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e32_8 e32_2
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f1 e22_4 e22_9
  obtain rfl:=f2 e31_32 e31_22
  obtain rfl:=f0 e41_22 e41_7
  obtain rfl:=f2 e1_41 e1_11
  obtain rfl:=f1 e12_41 e12_31
  obtain rfl:=f0 e26_12 e26_1
  obtain rfl:=f2 e45_21 e45_12
  exact n e16_26 e16_34 e16_45
  rcases g2 e20_8 with rfl|rfl
  obtain rfl:=f2 e6_20 e6_34
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f0 e4_43 e4_7
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e41_12 e41_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e32_31 e32_2
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e45_21 e45_12
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  rcases t v43 with rfl|rfl|rfl
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_30 e35_27 e35_29
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f0 e4_43 e4_7
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f1 e41_12 e41_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e32_31 e32_8
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e45_21 e45_12
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f1 e45_21 e45_12
  obtain rfl:=f0 e44_45 e44_8
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e9_32 e9_43
  exact n e22_4 e22_31 e22_9
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  rcases t v12 with rfl|rfl|rfl
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_12 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e26_12 e26_33
  obtain rfl:=f2 e45_21 e45_12
  exact n e16_26 e16_34 e16_45
  obtain rfl:=f0 e31_32 e31_12
  obtain rfl:=f1 e44_31 e44_8
  exact n e45_21 e45_44 e45_12
  rcases g1 e1_11 with rfl|rfl
  obtain rfl:=f1 e36_1 e36_38
  rcases g1 e33_36 with rfl|rfl
  rcases t v44 with rfl|rfl|rfl
  obtain rfl:=f2 e40_44 e40_36
  obtain rfl:=f1 e10_33 e10_40
  obtain rfl:=f2 e8_44 e8_10
  rcases g2 e20_8 with rfl|rfl
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e34_33 e34_6
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f0 e32_31 e32_2
  exact n e9_32 e9_43 e9_22
  rcases t v43 with rfl|rfl|rfl
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  obtain rfl:=f2 e6_35 e6_10
  obtain rfl:=f1 e30_35 e30_13
  exact n e34_33 e34_30 e34_6
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_44 e31_22
  obtain rfl:=f0 e32_31 e32_8
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_44 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  rcases t v22 with rfl|rfl|rfl
  obtain rfl:=f2 e31_22 e31_44
  rcases t v43 with rfl|rfl|rfl
  obtain rfl:=f1 e27_43 e27_13
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e35_6 e35_27
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_44 e8_20
  exact n e32_8 e32_2 e32_31
  obtain rfl:=f2 e10_33 e10_6
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e20_8 e20_6
  obtain rfl:=f1 e32_8 e32_31
  exact n e2_43 e2_32 e2_20
  obtain rfl:=f1 e34_33 e34_6
  obtain rfl:=f0 e35_27 e35_6
  exact n e30_35 e30_34 e30_13
  obtain rfl:=f2 e4_22 e4_43
  obtain rfl:=f0 e7_11 e7_4
  exact n e15_7 e15_43 e15_24
  obtain rfl:=f1 e9_22 e9_43
  obtain rfl:=f0 e32_9 e32_31
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_44
  obtain rfl:=f1 e10_33 e10_8
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e34_33 e34_6
  obtain rfl:=f0 e35_29 e35_6
  exact n e30_35 e30_34 e30_13
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f2 e4_7 e4_22
  obtain rfl:=f0 e43_15 e43_4
  obtain rfl:=f2 e9_43 e9_22
  obtain rfl:=f1 e27_43 e27_13
  rcases t v6 with rfl|rfl|rfl
  obtain rfl:=f2 e35_6 e35_27
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_44 e8_20
  exact n e32_8 e32_2 e32_9
  obtain rfl:=f2 e10_33 e10_6
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e20_8 e20_6
  obtain rfl:=f1 e32_8 e32_9
  exact n e2_43 e2_32 e2_20
  obtain rfl:=f1 e34_33 e34_6
  obtain rfl:=f0 e35_27 e35_6
  exact n e30_35 e30_34 e30_13
  obtain rfl:=f0 e31_44 e31_22
  obtain rfl:=f1 e41_1 e41_22
  obtain rfl:=f2 e12_31 e12_41
  obtain rfl:=f1 e26_1 e26_12
  obtain rfl:=f0 e45_44 e45_12
  exact n e16_45 e16_26 e16_46
  obtain rfl:=f0 e40_36 e40_44
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f0 e45_21 e45_44
  obtain rfl:=f1 e16_45 e16_46
  obtain rfl:=f2 e26_1 e26_16
  obtain rfl:=f2 e34_33 e34_16
  obtain rfl:=f1 e12_45 e12_26
  obtain rfl:=f0 e31_12 e31_44
  obtain rfl:=f2 e41_1 e41_12
  obtain rfl:=f0 e7_11 e7_41
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f1 e22_31 e22_41
  obtain rfl:=f2 e4_7 e4_22
  obtain rfl:=f0 e43_15 e43_4
  obtain rfl:=f2 e9_43 e9_22
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f1 e32_31 e32_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f0 e8_32 e8_44
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_34
  obtain rfl:=f1 e26_1 e26_33
  obtain rfl:=f0 e16_26 e16_46
  obtain rfl:=f1 e34_16 e34_33
  obtain rfl:=f0 e30_34 e30_13
  rcases g1 e12_26 with rfl|rfl
  rcases t v43 with rfl|rfl|rfl
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e35_30 e35_27
  obtain rfl:=f0 e6_34 e6_35
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f1 e41_1 e41_7
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f1 e31_12 e31_22
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f2 e32_9 e32_31
  obtain rfl:=f0 e2_43 e2_32
  rcases g1 e6_34 with rfl|rfl
  obtain rfl:=f1 e10_6 e10_33
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f0 e8_20 e8_32
  obtain rfl:=f1 e10_8 e10_6
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  rcases g2 e10_33 with rfl|rfl
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f1 e29_20 e29_43
  obtain rfl:=f2 e35_30 e35_29
  exact n e6_20 e6_10 e6_35
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f1 e22_9 e22_31
  obtain rfl:=f2 e41_1 e41_22
  obtain rfl:=f0 e4_22 e4_43
  exact n e7_4 e7_11 e7_41
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_36
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f1 e31_44 e31_12
  rcases t v20 with rfl|rfl|rfl
  obtain rfl:=f2 e6_20 e6_34
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e15_43 e15_24
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f2 e7_15 e7_11
  obtain rfl:=f2 e9_32 e9_43
  obtain rfl:=f0 e22_31 e22_9
  exact n e4_22 e4_43 e4_7
  obtain rfl:=f2 e8_44 e8_20
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e2_32 e2_20
  rcases t v4 with rfl|rfl|rfl
  obtain rfl:=f2 e22_4 e22_31
  obtain rfl:=f1 e43_4 e43_2
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f0 e43_4 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_30 e35_27 e35_29
  obtain rfl:=f0 e7_11 e7_4
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f0 e43_15 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_30 e35_27 e35_29
  obtain rfl:=f0 e6_34 e6_20
  obtain rfl:=f1 e8_44 e8_20
  exact n e10_6 e10_8 e10_33
  rcases g1 e7_11 with rfl|rfl
  obtain rfl:=f1 e15_7 e15_24
  obtain rfl:=f1 e41_7 e41_1
  rcases g2 e16_46 with rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e33_10 e33_26
  obtain rfl:=f1 e34_16 e34_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e22_9 e22_4
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f2 e45_16 e45_44
  exact n e12_31 e12_26 e12_45
  rcases g1 e6_10 with rfl|rfl
  rcases g0 e4_7 with rfl|rfl
  rcases g1 e12_26 with rfl|rfl
  rcases t v32 with rfl|rfl|rfl
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f2 e2_32 e2_20
  obtain rfl:=f0 e43_4 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_6 e35_27 e35_29
  obtain rfl:=f2 e31_12 e31_32
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_6 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_6 e35_27 e35_29
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f1 e31_12 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_12 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e2_32 e2_20
  obtain rfl:=f0 e43_4 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_6 e35_27 e35_29
  obtain rfl:=f0 e22_41 e22_4
  obtain rfl:=f0 e43_15 e43_4
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e35_6 e35_27
  obtain rfl:=f1 e29_43 e29_35
  obtain rfl:=f2 e20_6 e20_29
  obtain rfl:=f1 e2_43 e2_20
  obtain rfl:=f0 e8_10 e8_20
  obtain rfl:=f2 e32_8 e32_2
  obtain rfl:=f1 e31_22 e31_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e43_27 e43_15
  obtain rfl:=f1 e4_7 e4_43
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_10
  exact n e44_31 e44_45 e44_40
  obtain rfl:=f2 e32_2 e32_31
  obtain rfl:=f0 e8_10 e8_32
  obtain rfl:=f2 e44_8 e44_31
  obtain rfl:=f1 e45_16 e45_44
  obtain rfl:=f0 e21_45 e21_38
  exact n e40_21 e40_10 e40_44
  obtain rfl:=f0 e22_4 e22_31
  obtain rfl:=f1 e32_2 e32_31
  exact n e9_22 e9_32 e9_43
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_15 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  obtain rfl:=f0 e26_16 e26_1
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_38
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f2 e22_31 e22_41
  obtain rfl:=f1 e4_7 e4_22
  obtain rfl:=f0 e9_32 e9_22
  obtain rfl:=f2 e43_9 e43_4
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f0 e29_20 e29_43
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e35_29 e35_6
  exact n e30_34 e30_35 e30_13
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f2 e29_35 e29_20
  obtain rfl:=f0 e43_15 e43_29
  obtain rfl:=f2 e2_43 e2_20
  obtain rfl:=f1 e32_8 e32_2
  obtain rfl:=f2 e9_43 e9_32
  obtain rfl:=f0 e22_41 e22_9
  exact n e31_22 e31_32 e31_12
  obtain rfl:=f1 e44_45 e44_8
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f2 e22_31 e22_41
  obtain rfl:=f1 e4_7 e4_22
  obtain rfl:=f0 e9_32 e9_22
  obtain rfl:=f2 e43_9 e43_4
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_6
  exact n e29_35 e29_20 e29_43
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  exact n e40_36 e40_21 e40_10
  rcases g2 e16_46 with rfl|rfl
  obtain rfl:=f1 e26_16 e26_1
  rcases t v10 with rfl|rfl|rfl
  obtain rfl:=f2 e33_10 e33_26
  obtain rfl:=f1 e34_16 e34_33
  obtain rfl:=f2 e6_10 e6_34
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  rcases g2 e4_7 with rfl|rfl
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e12_31 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f2 e44_31 e44_45
  obtain rfl:=f1 e8_10 e8_44
  obtain rfl:=f0 e20_8 e20_6
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f2 e32_31 e32_8
  obtain rfl:=f1 e43_4 e43_29
  exact n e2_20 e2_43 e2_32
  obtain rfl:=f2 e22_4 e22_31
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e32_2 e32_31
  exact n e8_10 e8_20 e8_32
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f2 e29_20 e29_35
  exact n e43_4 e43_2 e43_29
  obtain rfl:=f0 e32_31 e32_2
  obtain rfl:=f1 e43_4 e43_2
  exact n e9_32 e9_43 e9_22
  obtain rfl:=f0 e12_26 e12_31
  obtain rfl:=f1 e22_4 e22_31
  exact n e41_12 e41_22 e41_1
  obtain rfl:=f2 e43_27 e43_4
  obtain rfl:=f0 e29_35 e29_43
  obtain rfl:=f1 e20_29 e20_6
  obtain rfl:=f0 e2_20 e2_43
  obtain rfl:=f2 e8_10 e8_20
  obtain rfl:=f1 e32_2 e32_8
  obtain rfl:=f0 e9_32 e9_43
  obtain rfl:=f2 e22_9 e22_4
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f2 e45_16 e45_44
  exact n e12_31 e12_26 e12_45
  rcases g2 e41_1 with rfl|rfl
  obtain rfl:=f2 e12_41 e12_26
  obtain rfl:=f1 e45_16 e45_12
  obtain rfl:=f0 e21_45 e21_38
  obtain rfl:=f2 e40_21 e40_10
  obtain rfl:=f0 e44_45 e44_40
  obtain rfl:=f2 e8_44 e8_10
  obtain rfl:=f1 e31_44 e31_12
  obtain rfl:=f0 e32_31 e32_8
  obtain rfl:=f2 e22_41 e22_31
  obtain rfl:=f1 e9_32 e9_22
  rcases g1 e6_10 with rfl|rfl
  obtain rfl:=f1 e20_6 e20_8
  obtain rfl:=f2 e2_32 e2_20
  obtain rfl:=f0 e43_9 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  exact n e35_6 e35_27 e35_29
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e43_27 e43_9
  obtain rfl:=f1 e2_32 e2_43
  obtain rfl:=f0 e20_2 e20_6
  exact n e29_20 e29_35 e29_43
  rcases g1 e40_10 with rfl|rfl
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e4_22 e4_7
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f2 e43_2 e43_4
  exact n e9_22 e9_32 e9_43
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f2 e8_32 e8_10
  obtain rfl:=f0 e20_2 e20_8
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  exact n e43_27 e43_2 e43_29
  obtain rfl:=f0 e43_4 e43_2
  obtain rfl:=f1 e27_43 e27_13
  rcases g0 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_43 e29_3
  obtain rfl:=f0 e35_27 e35_29
  obtain rfl:=f2 e6_35 e6_10
  obtain rfl:=f1 e30_35 e30_13
  exact n e34_16 e34_30 e34_6
  obtain rfl:=f1 e29_43 e29_3
  obtain rfl:=f0 e20_29 e20_2
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e35_27 e35_6
  exact n e30_35 e30_34 e30_13
  rcases g1 e8_10 with rfl|rfl
  obtain rfl:=f1 e44_8 e44_40
  obtain rfl:=f2 e45_16 e45_44
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  obtain rfl:=f2 e6_35 e6_10
  obtain rfl:=f1 e30_35 e30_13
  exact n e34_16 e34_30 e34_6
  rcases g2 e20_8 with rfl|rfl
  obtain rfl:=f2 e6_20 e6_10
  obtain rfl:=f1 e34_16 e34_6
  obtain rfl:=f0 e30_34 e30_13
  obtain rfl:=f1 e35_30 e35_6
  obtain rfl:=f0 e27_35 e27_13
  obtain rfl:=f2 e29_20 e29_35
  obtain rfl:=f1 e43_27 e43_29
  obtain rfl:=f2 e2_20 e2_43
  obtain rfl:=f0 e4_43 e4_7
  obtain rfl:=f2 e22_4 e22_41
  obtain rfl:=f0 e9_43 e9_22
  obtain rfl:=f1 e32_9 e32_2
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f2 e45_16 e45_44
  exact n e12_31 e12_26 e12_45
  rcases t v9 with rfl|rfl|rfl
  obtain rfl:=f2 e22_9 e22_41
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f0 e31_32 e31_22
  obtain rfl:=f1 e44_31 e44_8
  obtain rfl:=f2 e45_16 e45_44
  exact n e12_31 e12_26 e12_45
  obtain rfl:=f0 e32_9 e32_8
  obtain rfl:=f2 e2_32 e2_20
  obtain rfl:=f0 e43_9 e43_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  obtain rfl:=f2 e6_35 e6_10
  obtain rfl:=f1 e30_35 e30_13
  exact n e34_16 e34_30 e34_6
  obtain rfl:=f0 e22_41 e22_9
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  obtain rfl:=f2 e6_35 e6_10
  obtain rfl:=f1 e30_35 e30_13
  exact n e34_16 e34_30 e34_6
  obtain rfl:=f0 e33_26 e33_10
  obtain rfl:=f1 e36_33 e36_1
  obtain rfl:=f0 e40_36 e40_10
  obtain rfl:=f1 e21_40 e21_38
  obtain rfl:=f2 e45_16 e45_21
  obtain rfl:=f0 e12_26 e12_45
  obtain rfl:=f1 e41_12 e41_1
  obtain rfl:=f1 e44_40 e44_45
  obtain rfl:=f0 e8_44 e8_10
  obtain rfl:=f2 e31_12 e31_44
  obtain rfl:=f1 e32_8 e32_31
  obtain rfl:=f0 e22_41 e22_31
  obtain rfl:=f1 e4_22 e4_7
  obtain rfl:=f2 e9_22 e9_32
  obtain rfl:=f0 e43_4 e43_9
  obtain rfl:=f2 e2_43 e2_32
  obtain rfl:=f1 e20_8 e20_2
  obtain rfl:=f1 e27_43 e27_13
  obtain rfl:=f2 e29_43 e29_20
  obtain rfl:=f0 e35_27 e35_29
  exact n e6_35 e6_20 e6_10
  obtain rfl:=f0 e26_16 e26_1
  rcases t v10 with rfl|rfl|rfl
  rcases g2 e41_1 with rfl|rfl
  rcases g0 e40_10 with rfl|rfl
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e4_22 e4_7
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e32_2 e32_31
  obtain rfl:=f2 e8_10 e8_32
  obtain rfl:=f1 e20_2 e20_8
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_2 e43_27 e43_29
  obtain rfl:=f0 e32_2 e32_31
  obtain rfl:=f2 e43_4 e43_2
  exact n e9_32 e9_22 e9_43
  obtain rfl:=f1 e43_4 e43_2
  obtain rfl:=f0 e27_43 e27_13
  rcases g1 e3_22 with rfl|rfl
  obtain rfl:=f2 e29_3 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f0 e30_35 e30_13
  exact n e34_30 e34_16 e34_6
  obtain rfl:=f0 e29_43 e29_3
  obtain rfl:=f1 e20_29 e20_2
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e35_27 e35_6
  exact n e30_34 e30_35 e30_13
  rcases g0 e8_10 with rfl|rfl
  obtain rfl:=f0 e44_8 e44_40
  obtain rfl:=f2 e45_44 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e4_22 e4_7
  obtain rfl:=f2 e9_32 e9_22
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e20_8 e20_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f0 e30_35 e30_13
  exact n e34_30 e34_16 e34_6
  rcases g2 e20_8 with rfl|rfl
  rcases t v9 with rfl|rfl|rfl
  obtain rfl:=f1 e32_9 e32_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f1 e43_9 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f0 e30_35 e30_13
  exact n e34_30 e34_16 e34_6
  obtain rfl:=f2 e22_41 e22_9
  obtain rfl:=f0 e32_9 e32_8
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f0 e44_31 e44_8
  obtain rfl:=f2 e45_44 e45_16
  exact n e12_26 e12_31 e12_45
  obtain rfl:=f1 e22_41 e22_9
  obtain rfl:=f0 e4_22 e4_7
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  obtain rfl:=f2 e6_10 e6_35
  obtain rfl:=f0 e30_35 e30_13
  exact n e34_30 e34_16 e34_6
  obtain rfl:=f2 e6_10 e6_20
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e29_35 e29_20
  obtain rfl:=f0 e43_27 e43_29
  obtain rfl:=f2 e2_43 e2_20
  obtain rfl:=f1 e4_43 e4_7
  obtain rfl:=f2 e22_41 e22_4
  obtain rfl:=f1 e9_43 e9_22
  obtain rfl:=f0 e32_9 e32_2
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f0 e44_31 e44_8
  obtain rfl:=f2 e45_44 e45_16
  exact n e12_26 e12_31 e12_45
  obtain rfl:=f2 e12_26 e12_41
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f1 e21_45 e21_38
  obtain rfl:=f2 e40_10 e40_21
  obtain rfl:=f1 e44_45 e44_40
  obtain rfl:=f2 e8_10 e8_44
  obtain rfl:=f0 e31_44 e31_12
  obtain rfl:=f1 e32_31 e32_8
  obtain rfl:=f2 e22_31 e22_41
  obtain rfl:=f0 e9_32 e9_22
  rcases g0 e6_10 with rfl|rfl
  obtain rfl:=f0 e20_6 e20_8
  obtain rfl:=f2 e2_20 e2_32
  obtain rfl:=f1 e43_9 e43_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  exact n e35_27 e35_6 e35_29
  obtain rfl:=f0 e34_16 e34_6
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  obtain rfl:=f2 e43_9 e43_27
  obtain rfl:=f0 e2_32 e2_43
  obtain rfl:=f1 e20_2 e20_6
  exact n e29_35 e29_20 e29_43
  obtain rfl:=f2 e33_26 e33_10
  obtain rfl:=f0 e34_16 e34_33
  obtain rfl:=f2 e6_34 e6_10
  obtain rfl:=f1 e30_34 e30_13
  obtain rfl:=f0 e35_30 e35_6
  obtain rfl:=f1 e27_35 e27_13
  rcases g2 e4_7 with rfl|rfl
  obtain rfl:=f2 e43_4 e43_27
  obtain rfl:=f1 e29_35 e29_43
  obtain rfl:=f0 e20_29 e20_6
  obtain rfl:=f1 e2_20 e2_43
  obtain rfl:=f2 e8_20 e8_10
  obtain rfl:=f0 e32_2 e32_8
  obtain rfl:=f1 e9_32 e9_43
  obtain rfl:=f2 e22_4 e22_9
  obtain rfl:=f1 e31_32 e31_22
  obtain rfl:=f0 e44_31 e44_8
  obtain rfl:=f2 e45_44 e45_16
  exact n e12_26 e12_31 e12_45
  rcases t v31 with rfl|rfl|rfl
  obtain rfl:=f2 e22_31 e22_4
  rcases t v2 with rfl|rfl|rfl
  obtain rfl:=f1 e20_2 e20_6
  obtain rfl:=f2 e29_35 e29_20
  exact n e43_2 e43_4 e43_29
  obtain rfl:=f0 e20_2 e20_6
  obtain rfl:=f2 e32_31 e32_2
  exact n e8_20 e8_10 e8_32
  obtain rfl:=f1 e32_31 e32_2
  obtain rfl:=f0 e43_4 e43_2
  exact n e9_43 e9_32 e9_22
  obtain rfl:=f2 e12_26 e12_31
  obtain rfl:=f0 e45_16 e45_12
  obtain rfl:=f2 e44_45 e44_31
  obtain rfl:=f0 e8_10 e8_44
  obtain rfl:=f1 e20_8 e20_6
  obtain rfl:=f2 e29_35 e29_20
  obtain rfl:=f2 e32_8 e32_31
  obtain rfl:=f0 e43_4 e43_29
  exact n e2_43 e2_20 e2_32
  obtain rfl:=f1 e12_26 e12_31
  obtain rfl:=f0 e22_4 e22_31
  exact n e41_22 e41_12 e41_1
  obtain rfl:=f1 e33_26 e33_10
  obtain rfl:=f0 e36_33 e36_1
  obtain rfl:=f1 e40_36 e40_10
  obtain rfl:=f0 e21_40 e21_38
  obtain rfl:=f2 e45_21 e45_16
  obtain rfl:=f1 e12_26 e12_45
  obtain rfl:=f0 e41_12 e41_1
  obtain rfl:=f0 e44_40 e44_45
  obtain rfl:=f1 e8_44 e8_10
  obtain rfl:=f2 e31_44 e31_12
  obtain rfl:=f0 e32_8 e32_31
  obtain rfl:=f1 e22_41 e22_31
  obtain rfl:=f0 e4_22 e4_7
  obtain rfl:=f2 e9_32 e9_22
  obtain rfl:=f1 e43_4 e43_9
  obtain rfl:=f2 e2_32 e2_43
  obtain rfl:=f0 e20_8 e20_2
  obtain rfl:=f0 e27_43 e27_13
  obtain rfl:=f2 e29_20 e29_43
  obtain rfl:=f1 e35_27 e35_29
  exact n e6_20 e6_35 e6_10
  obtain rfl:=f0 e23_14 e23_5
  exact n e25_23 e25_14 e25_5

theorem main (col : ℕ → Fin 3) (h : ∀ e ∈ [(0, 14), (0, 19), (0, 24), (0, 42), (1, 11), (1, 26), (1, 36), (1, 41), (2, 20), (2, 32), (2, 43), (3, 22), (3, 29), (4, 7), (4, 22), (4, 43), (5, 23), (5, 25), (5, 42), (6, 10), (6, 20), (6, 34), (6, 35), (7, 11), (7, 15), (7, 41), (8, 10), (8, 20), (8, 32), (8, 44), (9, 22), (9, 32), (9, 43), (10, 33), (10, 37), (10, 40), (11, 17), (11, 38), (12, 26), (12, 31), (12, 41), (12, 45), (13, 18), (13, 27), (13, 30), (13, 39), (14, 18), (14, 23), (14, 24), (14, 25), (14, 28), (15, 24), (15, 43), (16, 26), (16, 34), (16, 45), (16, 46), (17, 18), (17, 19), (17, 28), (17, 39), (18, 38), (18, 46), (19, 42), (20, 29), (21, 38), (21, 40), (21, 45), (21, 46), (22, 31), (22, 41), (23, 25), (23, 27), (26, 33), (27, 35), (27, 43), (28, 42), (29, 35), (29, 43), (30, 34), (30, 35), (30, 46), (31, 32), (31, 44), (33, 34), (33, 36), (34, 37), (36, 38), (36, 40), (37, 39), (39, 43), (40, 44), (44, 45)], col e.1 ≠ col e.2)
    (k0 : col 0 = 0) (k14 : col 14 = 1) : False :=
  main2 (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) (col 10) (col 11) (col 12) (col 13) (col 14) (col 15) (col 16) (col 17) (col 18) (col 19) (col 20) (col 21) (col 22) (col 23) (col 24) (col 25) (col 26) (col 27) (col 28) (col 29) (col 30) (col 31) (col 32) (col 33) (col 34) (col 35) (col 36) (col 37) (col 38) (col 39) (col 40) (col 41) (col 42) (col 43) (col 44) (col 45) (col 46) (h (0, 14) (by simp)) (h (0, 19) (by simp)) (h (0, 24) (by simp)) (h (0, 42) (by simp)) (h (1, 11) (by simp)) (h (1, 26) (by simp)) (h (1, 36) (by simp)) (h (1, 41) (by simp)) (h (2, 20) (by simp)) (h (2, 32) (by simp)) (h (2, 43) (by simp)) (h (3, 22) (by simp)) (h (3, 29) (by simp)) (h (4, 7) (by simp)) (h (4, 22) (by simp)) (h (4, 43) (by simp)) (h (5, 23) (by simp)) (h (5, 25) (by simp)) (h (5, 42) (by simp)) (h (6, 10) (by simp)) (h (6, 20) (by simp)) (h (6, 34) (by simp)) (h (6, 35) (by simp)) (h (7, 11) (by simp)) (h (7, 15) (by simp)) (h (7, 41) (by simp)) (h (8, 10) (by simp)) (h (8, 20) (by simp)) (h (8, 32) (by simp)) (h (8, 44) (by simp)) (h (9, 22) (by simp)) (h (9, 32) (by simp)) (h (9, 43) (by simp)) (h (10, 33) (by simp)) (h (10, 37) (by simp)) (h (10, 40) (by simp)) (h (11, 17) (by simp)) (h (11, 38) (by simp)) (h (12, 26) (by simp)) (h (12, 31) (by simp)) (h (12, 41) (by simp)) (h (12, 45) (by simp)) (h (13, 18) (by simp)) (h (13, 27) (by simp)) (h (13, 30) (by simp)) (h (13, 39) (by simp)) (h (14, 18) (by simp)) (h (14, 23) (by simp)) (h (14, 24) (by simp)) (h (14, 25) (by simp)) (h (14, 28) (by simp)) (h (15, 24) (by simp)) (h (15, 43) (by simp)) (h (16, 26) (by simp)) (h (16, 34) (by simp)) (h (16, 45) (by simp)) (h (16, 46) (by simp)) (h (17, 18) (by simp)) (h (17, 19) (by simp)) (h (17, 28) (by simp)) (h (17, 39) (by simp)) (h (18, 38) (by simp)) (h (18, 46) (by simp)) (h (19, 42) (by simp)) (h (20, 29) (by simp)) (h (21, 38) (by simp)) (h (21, 40) (by simp)) (h (21, 45) (by simp)) (h (21, 46) (by simp)) (h (22, 31) (by simp)) (h (22, 41) (by simp)) (h (23, 25) (by simp)) (h (23, 27) (by simp)) (h (26, 33) (by simp)) (h (27, 35) (by simp)) (h (27, 43) (by simp)) (h (28, 42) (by simp)) (h (29, 35) (by simp)) (h (29, 43) (by simp)) (h (30, 34) (by simp)) (h (30, 35) (by simp)) (h (30, 46) (by simp)) (h (31, 32) (by simp)) (h (31, 44) (by simp)) (h (33, 34) (by simp)) (h (33, 36) (by simp)) (h (34, 37) (by simp)) (h (36, 38) (by simp)) (h (36, 40) (by simp)) (h (37, 39) (by simp)) (h (39, 43) (by simp)) (h (40, 44) (by simp)) (h (44, 45) (by simp)) k0 k14

end PEqualNP.Outside.L_lib_27572_aux

open PEqualNP.Outside.L_lib_27572_aux in
theorem PEqualNP.Outside.L_lib_27572 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 14), (0, 19), (0, 24), (0, 42), (1, 11), (1, 26), (1, 36), (1, 41), (2, 20), (2, 32), (2, 43), (3, 22), (3, 29), (4, 7), (4, 22), (4, 43), (5, 23), (5, 25), (5, 42), (6, 10), (6, 20), (6, 34), (6, 35), (7, 11), (7, 15), (7, 41), (8, 10), (8, 20), (8, 32), (8, 44), (9, 22), (9, 32), (9, 43), (10, 33), (10, 37), (10, 40), (11, 17), (11, 38), (12, 26), (12, 31), (12, 41), (12, 45), (13, 18), (13, 27), (13, 30), (13, 39), (14, 18), (14, 23), (14, 24), (14, 25), (14, 28), (15, 24), (15, 43), (16, 26), (16, 34), (16, 45), (16, 46), (17, 18), (17, 19), (17, 28), (17, 39), (18, 38), (18, 46), (19, 42), (20, 29), (21, 38), (21, 40), (21, 45), (21, 46), (22, 31), (22, 41), (23, 25), (23, 27), (26, 33), (27, 35), (27, 43), (28, 42), (29, 35), (29, 43), (30, 34), (30, 35), (30, 46), (31, 32), (31, 44), (33, 34), (33, 36), (34, 37), (36, 38), (36, 40), (37, 39), (39, 43), (40, 44), (44, 45)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hab : col 0 ≠ col 14 := h (0, 14) (by simp)
  obtain ⟨hinj, h0, h14⟩ := perm _ _ hab
  exact main (fun i => s (col 0) (col 14) (col i))
    (fun e he heq => h e he (hinj _ _ heq)) h0 h14
