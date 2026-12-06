import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27395_aux

theorem f3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

def g (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem g_inj : ∀ a b x y : Fin 3, a ≠ b → x ≠ y → g a b x ≠ g a b y := by decide
theorem g_a : ∀ a b : Fin 3, g a b a = 0 := by decide
theorem g_b : ∀ a b : Fin 3, a ≠ b → g a b b = 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main (col : ℕ → Fin 3) (H24 : col 24 = 0) (H7 : col 7 = 1)
    (h : ∀ e ∈ [(0, 7), (0, 25), (0, 26), (0, 29), (1, 11), (1, 17), (1, 18), (1, 27), (2, 6), (2, 9), (2, 19), (2, 21), (3, 15), (3, 16), (4, 5), (4, 15), (4, 19), (4, 21), (5, 20), (5, 24), (6, 24), (6, 29), (7, 22), (7, 24), (8, 15), (8, 23), (8, 24), (9, 26), (9, 29), (9, 30), (10, 17), (10, 18), (10, 22), (10, 32), (11, 13), (11, 23), (11, 31), (12, 15), (12, 21), (12, 24), (13, 20), (13, 24), (14, 18), (14, 22), (14, 24), (15, 16), (15, 20), (17, 24), (18, 31), (19, 24), (20, 23), (21, 30), (22, 25), (23, 27), (24, 26), (24, 27), (24, 28), (24, 30), (24, 31), (24, 32), (25, 28), (25, 32), (28, 29)], col e.1 ≠ col e.2) : False := by
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq, IsEmpty.forall_iff, implies_true, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62⟩ := h
  generalize col 0 = x0 at *
  generalize col 1 = x1 at *
  generalize col 2 = x2 at *
  generalize col 4 = x4 at *
  generalize col 5 = x5 at *
  generalize col 6 = x6 at *
  generalize col 7 = x7 at *
  generalize col 8 = x8 at *
  generalize col 9 = x9 at *
  generalize col 10 = x10 at *
  generalize col 11 = x11 at *
  generalize col 12 = x12 at *
  generalize col 13 = x13 at *
  generalize col 14 = x14 at *
  generalize col 15 = x15 at *
  generalize col 17 = x17 at *
  generalize col 18 = x18 at *
  generalize col 19 = x19 at *
  generalize col 20 = x20 at *
  generalize col 21 = x21 at *
  generalize col 22 = x22 at *
  generalize col 23 = x23 at *
  generalize col 24 = x24 at *
  generalize col 25 = x25 at *
  generalize col 26 = x26 at *
  generalize col 27 = x27 at *
  generalize col 28 = x28 at *
  generalize col 29 = x29 at *
  generalize col 30 = x30 at *
  generalize col 31 = x31 at *
  generalize col 32 = x32 at *
  subst H24
  subst H7
  rcases f3 x31 with rfl | rfl | rfl
  · exact absurd rfl h58
  · skip
    rcases f3 x0 with rfl | rfl | rfl
    · skip
      rcases f3 x11 with rfl | rfl | rfl
      · skip
        rcases f3 x6 with rfl | rfl | rfl
        · exact absurd rfl h20
        · skip
          rcases f3 x29 with rfl | rfl | rfl
          · exact absurd rfl h3
          · exact absurd rfl h21
          · skip
            rcases f3 x28 with rfl | rfl | rfl
            · exact absurd rfl h56
            · skip
              rcases f3 x25 with rfl | rfl | rfl
              · exact absurd rfl h1
              · exact absurd rfl h60
              · skip
                rcases f3 x22 with rfl | rfl | rfl
                · skip
                  rcases f3 x32 with rfl | rfl | rfl
                  · exact absurd rfl h59
                  · skip
                    rcases f3 x10 with rfl | rfl | rfl
                    · exact absurd rfl h32
                    · exact absurd rfl h33
                    · skip
                      rcases f3 x18 with rfl | rfl | rfl
                      · skip
                        rcases f3 x17 with rfl | rfl | rfl
                        · exact absurd rfl h47
                        · skip
                          rcases f3 x1 with rfl | rfl | rfl
                          · exact absurd rfl h4
                          · exact absurd rfl h5
                          · skip
                            rcases f3 x27 with rfl | rfl | rfl
                            · exact absurd rfl h55
                            · skip
                              rcases f3 x23 with rfl | rfl | rfl
                              · exact absurd rfl h35
                              · exact absurd rfl h53
                              · skip
                                rcases f3 x8 with rfl | rfl | rfl
                                · exact absurd rfl h26
                                · skip
                                  rcases f3 x2 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x9 with rfl | rfl | rfl
                                    · exact absurd rfl h9
                                    · skip
                                      rcases f3 x26 with rfl | rfl | rfl
                                      · exact absurd rfl h2
                                      · exact absurd rfl h27
                                      · skip
                                        rcases f3 x30 with rfl | rfl | rfl
                                        · exact absurd rfl h57
                                        · exact absurd rfl h29
                                        · skip
                                          rcases f3 x21 with rfl | rfl | rfl
                                          · exact absurd rfl h11
                                          · skip
                                            rcases f3 x12 with rfl | rfl | rfl
                                            · exact absurd rfl h39
                                            · exact absurd rfl h38
                                            · skip
                                              rcases f3 x15 with rfl | rfl | rfl
                                              · skip
                                                rcases f3 x4 with rfl | rfl | rfl
                                                · exact absurd rfl h15
                                                · exact absurd rfl h17
                                                · skip
                                                  rcases f3 x20 with rfl | rfl | rfl
                                                  · exact absurd rfl h46
                                                  · skip
                                                    rcases f3 x5 with rfl | rfl | rfl
                                                    · exact absurd rfl h19
                                                    · exact absurd rfl h18
                                                    · exact absurd rfl h14
                                                  · exact absurd rfl h50
                                              · exact absurd rfl h24
                                              · exact absurd rfl h37
                                          · exact absurd rfl h51
                                    · exact absurd rfl h28
                                  · exact absurd rfl h8
                                  · skip
                                    rcases f3 x19 with rfl | rfl | rfl
                                    · exact absurd rfl h49
                                    · skip
                                      rcases f3 x4 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · exact absurd rfl h15
                                        · exact absurd rfl h24
                                        · skip
                                          rcases f3 x21 with rfl | rfl | rfl
                                          · exact absurd rfl h17
                                          · skip
                                            rcases f3 x12 with rfl | rfl | rfl
                                            · exact absurd rfl h39
                                            · exact absurd rfl h38
                                            · exact absurd rfl h37
                                          · exact absurd rfl h11
                                      · exact absurd rfl h16
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · exact absurd rfl h46
                                          · skip
                                            rcases f3 x5 with rfl | rfl | rfl
                                            · exact absurd rfl h19
                                            · exact absurd rfl h18
                                            · exact absurd rfl h14
                                          · exact absurd rfl h50
                                        · exact absurd rfl h24
                                        · exact absurd rfl h15
                                    · exact absurd rfl h10
                                · exact absurd rfl h25
                            · exact absurd rfl h7
                        · exact absurd rfl h30
                      · exact absurd rfl h48
                      · exact absurd rfl h31
                  · exact absurd rfl h61
                · exact absurd rfl h22
                · exact absurd rfl h52
            · exact absurd rfl h62
        · skip
          rcases f3 x29 with rfl | rfl | rfl
          · exact absurd rfl h3
          · skip
            rcases f3 x28 with rfl | rfl | rfl
            · exact absurd rfl h56
            · exact absurd rfl h62
            · skip
              rcases f3 x25 with rfl | rfl | rfl
              · exact absurd rfl h1
              · skip
                rcases f3 x32 with rfl | rfl | rfl
                · exact absurd rfl h59
                · exact absurd rfl h61
                · skip
                  rcases f3 x1 with rfl | rfl | rfl
                  · exact absurd rfl h4
                  · skip
                    rcases f3 x17 with rfl | rfl | rfl
                    · exact absurd rfl h47
                    · exact absurd rfl h5
                    · skip
                      rcases f3 x27 with rfl | rfl | rfl
                      · exact absurd rfl h55
                      · exact absurd rfl h7
                      · skip
                        rcases f3 x23 with rfl | rfl | rfl
                        · exact absurd rfl h35
                        · skip
                          rcases f3 x8 with rfl | rfl | rfl
                          · exact absurd rfl h26
                          · exact absurd rfl h25
                          · skip
                            rcases f3 x2 with rfl | rfl | rfl
                            · skip
                              rcases f3 x9 with rfl | rfl | rfl
                              · exact absurd rfl h9
                              · exact absurd rfl h28
                              · skip
                                rcases f3 x26 with rfl | rfl | rfl
                                · exact absurd rfl h2
                                · skip
                                  rcases f3 x30 with rfl | rfl | rfl
                                  · exact absurd rfl h57
                                  · skip
                                    rcases f3 x21 with rfl | rfl | rfl
                                    · exact absurd rfl h11
                                    · exact absurd rfl h51
                                    · skip
                                      rcases f3 x12 with rfl | rfl | rfl
                                      · exact absurd rfl h39
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x4 with rfl | rfl | rfl
                                          · exact absurd rfl h15
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x5 with rfl | rfl | rfl
                                              · exact absurd rfl h19
                                              · exact absurd rfl h14
                                              · exact absurd rfl h18
                                          · exact absurd rfl h17
                                        · exact absurd rfl h37
                                        · exact absurd rfl h24
                                      · exact absurd rfl h38
                                  · exact absurd rfl h29
                                · exact absurd rfl h27
                            · skip
                              rcases f3 x19 with rfl | rfl | rfl
                              · exact absurd rfl h49
                              · exact absurd rfl h10
                              · skip
                                rcases f3 x4 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x15 with rfl | rfl | rfl
                                  · exact absurd rfl h15
                                  · skip
                                    rcases f3 x21 with rfl | rfl | rfl
                                    · exact absurd rfl h17
                                    · exact absurd rfl h11
                                    · skip
                                      rcases f3 x12 with rfl | rfl | rfl
                                      · exact absurd rfl h39
                                      · exact absurd rfl h37
                                      · exact absurd rfl h38
                                  · exact absurd rfl h24
                                · skip
                                  rcases f3 x15 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x20 with rfl | rfl | rfl
                                    · exact absurd rfl h46
                                    · exact absurd rfl h50
                                    · skip
                                      rcases f3 x5 with rfl | rfl | rfl
                                      · exact absurd rfl h19
                                      · exact absurd rfl h14
                                      · exact absurd rfl h18
                                  · exact absurd rfl h15
                                  · exact absurd rfl h24
                                · exact absurd rfl h16
                            · exact absurd rfl h8
                        · exact absurd rfl h53
                  · skip
                    rcases f3 x18 with rfl | rfl | rfl
                    · skip
                      rcases f3 x10 with rfl | rfl | rfl
                      · exact absurd rfl h31
                      · skip
                        rcases f3 x17 with rfl | rfl | rfl
                        · exact absurd rfl h47
                        · exact absurd rfl h30
                        · exact absurd rfl h5
                      · exact absurd rfl h33
                    · exact absurd rfl h48
                    · exact absurd rfl h6
              · exact absurd rfl h60
          · exact absurd rfl h21
      · exact absurd rfl h36
      · skip
        rcases f3 x13 with rfl | rfl | rfl
        · exact absurd rfl h41
        · skip
          rcases f3 x32 with rfl | rfl | rfl
          · exact absurd rfl h59
          · skip
            rcases f3 x25 with rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h61
            · skip
              rcases f3 x22 with rfl | rfl | rfl
              · skip
                rcases f3 x10 with rfl | rfl | rfl
                · exact absurd rfl h32
                · exact absurd rfl h33
                · skip
                  rcases f3 x18 with rfl | rfl | rfl
                  · skip
                    rcases f3 x1 with rfl | rfl | rfl
                    · exact absurd rfl h6
                    · skip
                      rcases f3 x17 with rfl | rfl | rfl
                      · exact absurd rfl h47
                      · exact absurd rfl h5
                      · exact absurd rfl h30
                    · exact absurd rfl h4
                  · exact absurd rfl h48
                  · exact absurd rfl h31
              · exact absurd rfl h22
              · exact absurd rfl h52
          · skip
            rcases f3 x25 with rfl | rfl | rfl
            · exact absurd rfl h1
            · skip
              rcases f3 x28 with rfl | rfl | rfl
              · exact absurd rfl h56
              · exact absurd rfl h60
              · skip
                rcases f3 x29 with rfl | rfl | rfl
                · exact absurd rfl h3
                · skip
                  rcases f3 x6 with rfl | rfl | rfl
                  · exact absurd rfl h20
                  · exact absurd rfl h21
                  · skip
                    rcases f3 x1 with rfl | rfl | rfl
                    · skip
                      rcases f3 x18 with rfl | rfl | rfl
                      · exact absurd rfl h6
                      · exact absurd rfl h48
                      · skip
                        rcases f3 x14 with rfl | rfl | rfl
                        · exact absurd rfl h44
                        · skip
                          rcases f3 x2 with rfl | rfl | rfl
                          · skip
                            rcases f3 x9 with rfl | rfl | rfl
                            · exact absurd rfl h9
                            · exact absurd rfl h28
                            · skip
                              rcases f3 x26 with rfl | rfl | rfl
                              · exact absurd rfl h2
                              · skip
                                rcases f3 x30 with rfl | rfl | rfl
                                · exact absurd rfl h57
                                · skip
                                  rcases f3 x21 with rfl | rfl | rfl
                                  · exact absurd rfl h11
                                  · exact absurd rfl h51
                                  · skip
                                    rcases f3 x12 with rfl | rfl | rfl
                                    · exact absurd rfl h39
                                    · skip
                                      rcases f3 x4 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · exact absurd rfl h15
                                        · exact absurd rfl h37
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x23 with rfl | rfl | rfl
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x8 with rfl | rfl | rfl
                                              · exact absurd rfl h26
                                              · exact absurd rfl h25
                                              · exact absurd rfl h24
                                            · exact absurd rfl h35
                                          · exact absurd rfl h40
                                          · exact absurd rfl h46
                                      · skip
                                        rcases f3 x5 with rfl | rfl | rfl
                                        · exact absurd rfl h19
                                        · exact absurd rfl h14
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x23 with rfl | rfl | rfl
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x8 with rfl | rfl | rfl
                                                · exact absurd rfl h26
                                                · exact absurd rfl h25
                                                · exact absurd rfl h24
                                              · exact absurd rfl h35
                                          · exact absurd rfl h40
                                          · exact absurd rfl h18
                                      · exact absurd rfl h17
                                    · exact absurd rfl h38
                                · exact absurd rfl h29
                              · exact absurd rfl h27
                          · skip
                            rcases f3 x19 with rfl | rfl | rfl
                            · exact absurd rfl h49
                            · exact absurd rfl h10
                            · skip
                              rcases f3 x4 with rfl | rfl | rfl
                              · skip
                                rcases f3 x21 with rfl | rfl | rfl
                                · exact absurd rfl h17
                                · exact absurd rfl h11
                                · skip
                                  rcases f3 x12 with rfl | rfl | rfl
                                  · exact absurd rfl h39
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h15
                                    · exact absurd rfl h37
                                    · skip
                                      rcases f3 x20 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x23 with rfl | rfl | rfl
                                        · exact absurd rfl h50
                                        · skip
                                          rcases f3 x8 with rfl | rfl | rfl
                                          · exact absurd rfl h26
                                          · exact absurd rfl h25
                                          · exact absurd rfl h24
                                        · exact absurd rfl h35
                                      · exact absurd rfl h40
                                      · exact absurd rfl h46
                                  · exact absurd rfl h38
                              · skip
                                rcases f3 x5 with rfl | rfl | rfl
                                · exact absurd rfl h19
                                · exact absurd rfl h14
                                · skip
                                  rcases f3 x20 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h46
                                    · exact absurd rfl h15
                                    · skip
                                      rcases f3 x23 with rfl | rfl | rfl
                                      · exact absurd rfl h50
                                      · skip
                                        rcases f3 x8 with rfl | rfl | rfl
                                        · exact absurd rfl h26
                                        · exact absurd rfl h25
                                        · exact absurd rfl h24
                                      · exact absurd rfl h35
                                  · exact absurd rfl h40
                                  · exact absurd rfl h18
                              · exact absurd rfl h16
                          · exact absurd rfl h8
                        · exact absurd rfl h42
                    · skip
                      rcases f3 x17 with rfl | rfl | rfl
                      · exact absurd rfl h47
                      · exact absurd rfl h5
                      · skip
                        rcases f3 x27 with rfl | rfl | rfl
                        · exact absurd rfl h55
                        · exact absurd rfl h7
                        · skip
                          rcases f3 x2 with rfl | rfl | rfl
                          · skip
                            rcases f3 x9 with rfl | rfl | rfl
                            · exact absurd rfl h9
                            · exact absurd rfl h28
                            · skip
                              rcases f3 x26 with rfl | rfl | rfl
                              · exact absurd rfl h2
                              · skip
                                rcases f3 x30 with rfl | rfl | rfl
                                · exact absurd rfl h57
                                · skip
                                  rcases f3 x21 with rfl | rfl | rfl
                                  · exact absurd rfl h11
                                  · exact absurd rfl h51
                                  · skip
                                    rcases f3 x12 with rfl | rfl | rfl
                                    · exact absurd rfl h39
                                    · skip
                                      rcases f3 x4 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · exact absurd rfl h15
                                        · exact absurd rfl h37
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x23 with rfl | rfl | rfl
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x8 with rfl | rfl | rfl
                                              · exact absurd rfl h26
                                              · exact absurd rfl h25
                                              · exact absurd rfl h24
                                            · exact absurd rfl h35
                                          · exact absurd rfl h40
                                          · exact absurd rfl h46
                                      · skip
                                        rcases f3 x5 with rfl | rfl | rfl
                                        · exact absurd rfl h19
                                        · exact absurd rfl h14
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x23 with rfl | rfl | rfl
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x8 with rfl | rfl | rfl
                                                · exact absurd rfl h26
                                                · exact absurd rfl h25
                                                · exact absurd rfl h24
                                              · exact absurd rfl h35
                                          · exact absurd rfl h40
                                          · exact absurd rfl h18
                                      · exact absurd rfl h17
                                    · exact absurd rfl h38
                                · exact absurd rfl h29
                              · exact absurd rfl h27
                          · skip
                            rcases f3 x19 with rfl | rfl | rfl
                            · exact absurd rfl h49
                            · exact absurd rfl h10
                            · skip
                              rcases f3 x4 with rfl | rfl | rfl
                              · skip
                                rcases f3 x21 with rfl | rfl | rfl
                                · exact absurd rfl h17
                                · exact absurd rfl h11
                                · skip
                                  rcases f3 x12 with rfl | rfl | rfl
                                  · exact absurd rfl h39
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h15
                                    · exact absurd rfl h37
                                    · skip
                                      rcases f3 x20 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x23 with rfl | rfl | rfl
                                        · exact absurd rfl h50
                                        · skip
                                          rcases f3 x8 with rfl | rfl | rfl
                                          · exact absurd rfl h26
                                          · exact absurd rfl h25
                                          · exact absurd rfl h24
                                        · exact absurd rfl h35
                                      · exact absurd rfl h40
                                      · exact absurd rfl h46
                                  · exact absurd rfl h38
                              · skip
                                rcases f3 x5 with rfl | rfl | rfl
                                · exact absurd rfl h19
                                · exact absurd rfl h14
                                · skip
                                  rcases f3 x20 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h46
                                    · exact absurd rfl h15
                                    · skip
                                      rcases f3 x23 with rfl | rfl | rfl
                                      · exact absurd rfl h50
                                      · skip
                                        rcases f3 x8 with rfl | rfl | rfl
                                        · exact absurd rfl h26
                                        · exact absurd rfl h25
                                        · exact absurd rfl h24
                                      · exact absurd rfl h35
                                  · exact absurd rfl h40
                                  · exact absurd rfl h18
                              · exact absurd rfl h16
                          · exact absurd rfl h8
                    · exact absurd rfl h4
                · exact absurd rfl h62
            · exact absurd rfl h61
        · exact absurd rfl h34
    · exact absurd rfl h0
    · skip
      rcases f3 x26 with rfl | rfl | rfl
      · exact absurd rfl h54
      · skip
        rcases f3 x9 with rfl | rfl | rfl
        · skip
          rcases f3 x29 with rfl | rfl | rfl
          · exact absurd rfl h28
          · skip
            rcases f3 x6 with rfl | rfl | rfl
            · exact absurd rfl h20
            · exact absurd rfl h21
            · skip
              rcases f3 x2 with rfl | rfl | rfl
              · exact absurd rfl h9
              · skip
                rcases f3 x19 with rfl | rfl | rfl
                · exact absurd rfl h49
                · exact absurd rfl h10
                · skip
                  rcases f3 x28 with rfl | rfl | rfl
                  · exact absurd rfl h56
                  · exact absurd rfl h62
                  · skip
                    rcases f3 x4 with rfl | rfl | rfl
                    · skip
                      rcases f3 x21 with rfl | rfl | rfl
                      · exact absurd rfl h17
                      · exact absurd rfl h11
                      · skip
                        rcases f3 x12 with rfl | rfl | rfl
                        · exact absurd rfl h39
                        · skip
                          rcases f3 x15 with rfl | rfl | rfl
                          · exact absurd rfl h15
                          · exact absurd rfl h37
                          · skip
                            rcases f3 x8 with rfl | rfl | rfl
                            · exact absurd rfl h26
                            · skip
                              rcases f3 x30 with rfl | rfl | rfl
                              · exact absurd rfl h29
                              · skip
                                rcases f3 x11 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x23 with rfl | rfl | rfl
                                  · exact absurd rfl h35
                                  · exact absurd rfl h25
                                  · skip
                                    rcases f3 x27 with rfl | rfl | rfl
                                    · exact absurd rfl h55
                                    · skip
                                      rcases f3 x1 with rfl | rfl | rfl
                                      · exact absurd rfl h4
                                      · exact absurd rfl h7
                                      · skip
                                        rcases f3 x18 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x17 with rfl | rfl | rfl
                                          · exact absurd rfl h47
                                          · skip
                                            rcases f3 x10 with rfl | rfl | rfl
                                            · exact absurd rfl h31
                                            · exact absurd rfl h30
                                            · skip
                                              rcases f3 x22 with rfl | rfl | rfl
                                              · skip
                                                rcases f3 x25 with rfl | rfl | rfl
                                                · exact absurd rfl h52
                                                · skip
                                                  rcases f3 x32 with rfl | rfl | rfl
                                                  · exact absurd rfl h59
                                                  · exact absurd rfl h61
                                                  · exact absurd rfl h33
                                                · exact absurd rfl h1
                                              · exact absurd rfl h22
                                              · exact absurd rfl h32
                                          · exact absurd rfl h5
                                        · exact absurd rfl h48
                                        · exact absurd rfl h6
                                    · exact absurd rfl h53
                                · exact absurd rfl h36
                                · skip
                                  rcases f3 x23 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x20 with rfl | rfl | rfl
                                    · exact absurd rfl h50
                                    · skip
                                      rcases f3 x13 with rfl | rfl | rfl
                                      · exact absurd rfl h41
                                      · exact absurd rfl h40
                                      · exact absurd rfl h34
                                    · exact absurd rfl h46
                                  · exact absurd rfl h25
                                  · exact absurd rfl h35
                              · exact absurd rfl h51
                            · exact absurd rfl h24
                        · exact absurd rfl h38
                    · skip
                      rcases f3 x5 with rfl | rfl | rfl
                      · exact absurd rfl h19
                      · exact absurd rfl h14
                      · skip
                        rcases f3 x11 with rfl | rfl | rfl
                        · skip
                          rcases f3 x1 with rfl | rfl | rfl
                          · exact absurd rfl h4
                          · skip
                            rcases f3 x17 with rfl | rfl | rfl
                            · exact absurd rfl h47
                            · exact absurd rfl h5
                            · skip
                              rcases f3 x27 with rfl | rfl | rfl
                              · exact absurd rfl h55
                              · exact absurd rfl h7
                              · skip
                                rcases f3 x23 with rfl | rfl | rfl
                                · exact absurd rfl h35
                                · skip
                                  rcases f3 x20 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h46
                                    · exact absurd rfl h15
                                    · skip
                                      rcases f3 x8 with rfl | rfl | rfl
                                      · exact absurd rfl h26
                                      · exact absurd rfl h25
                                      · exact absurd rfl h24
                                  · exact absurd rfl h50
                                  · exact absurd rfl h18
                                · exact absurd rfl h53
                          · skip
                            rcases f3 x18 with rfl | rfl | rfl
                            · skip
                              rcases f3 x17 with rfl | rfl | rfl
                              · exact absurd rfl h47
                              · skip
                                rcases f3 x10 with rfl | rfl | rfl
                                · exact absurd rfl h31
                                · exact absurd rfl h30
                                · skip
                                  rcases f3 x22 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x25 with rfl | rfl | rfl
                                    · exact absurd rfl h52
                                    · skip
                                      rcases f3 x32 with rfl | rfl | rfl
                                      · exact absurd rfl h59
                                      · exact absurd rfl h61
                                      · exact absurd rfl h33
                                    · exact absurd rfl h1
                                  · exact absurd rfl h22
                                  · exact absurd rfl h32
                              · exact absurd rfl h5
                            · exact absurd rfl h48
                            · exact absurd rfl h6
                        · exact absurd rfl h36
                        · skip
                          rcases f3 x13 with rfl | rfl | rfl
                          · exact absurd rfl h41
                          · skip
                            rcases f3 x20 with rfl | rfl | rfl
                            · skip
                              rcases f3 x15 with rfl | rfl | rfl
                              · exact absurd rfl h46
                              · exact absurd rfl h15
                              · skip
                                rcases f3 x23 with rfl | rfl | rfl
                                · exact absurd rfl h50
                                · skip
                                  rcases f3 x8 with rfl | rfl | rfl
                                  · exact absurd rfl h26
                                  · exact absurd rfl h25
                                  · exact absurd rfl h24
                                · exact absurd rfl h35
                            · exact absurd rfl h40
                            · exact absurd rfl h18
                          · exact absurd rfl h34
                    · exact absurd rfl h16
              · exact absurd rfl h8
          · exact absurd rfl h3
        · exact absurd rfl h27
        · skip
          rcases f3 x30 with rfl | rfl | rfl
          · exact absurd rfl h57
          · skip
            rcases f3 x2 with rfl | rfl | rfl
            · skip
              rcases f3 x21 with rfl | rfl | rfl
              · exact absurd rfl h11
              · exact absurd rfl h51
              · skip
                rcases f3 x12 with rfl | rfl | rfl
                · exact absurd rfl h39
                · skip
                  rcases f3 x4 with rfl | rfl | rfl
                  · skip
                    rcases f3 x15 with rfl | rfl | rfl
                    · exact absurd rfl h15
                    · exact absurd rfl h37
                    · skip
                      rcases f3 x8 with rfl | rfl | rfl
                      · exact absurd rfl h26
                      · skip
                        rcases f3 x11 with rfl | rfl | rfl
                        · skip
                          rcases f3 x23 with rfl | rfl | rfl
                          · exact absurd rfl h35
                          · exact absurd rfl h25
                          · skip
                            rcases f3 x27 with rfl | rfl | rfl
                            · exact absurd rfl h55
                            · skip
                              rcases f3 x1 with rfl | rfl | rfl
                              · exact absurd rfl h4
                              · exact absurd rfl h7
                              · skip
                                rcases f3 x18 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x17 with rfl | rfl | rfl
                                  · exact absurd rfl h47
                                  · skip
                                    rcases f3 x10 with rfl | rfl | rfl
                                    · exact absurd rfl h31
                                    · exact absurd rfl h30
                                    · skip
                                      rcases f3 x22 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x25 with rfl | rfl | rfl
                                        · exact absurd rfl h52
                                        · skip
                                          rcases f3 x32 with rfl | rfl | rfl
                                          · exact absurd rfl h59
                                          · exact absurd rfl h61
                                          · exact absurd rfl h33
                                        · exact absurd rfl h1
                                      · exact absurd rfl h22
                                      · exact absurd rfl h32
                                  · exact absurd rfl h5
                                · exact absurd rfl h48
                                · exact absurd rfl h6
                            · exact absurd rfl h53
                        · exact absurd rfl h36
                        · skip
                          rcases f3 x23 with rfl | rfl | rfl
                          · skip
                            rcases f3 x20 with rfl | rfl | rfl
                            · exact absurd rfl h50
                            · skip
                              rcases f3 x13 with rfl | rfl | rfl
                              · exact absurd rfl h41
                              · exact absurd rfl h40
                              · exact absurd rfl h34
                            · exact absurd rfl h46
                          · exact absurd rfl h25
                          · exact absurd rfl h35
                      · exact absurd rfl h24
                  · skip
                    rcases f3 x5 with rfl | rfl | rfl
                    · exact absurd rfl h19
                    · exact absurd rfl h14
                    · skip
                      rcases f3 x19 with rfl | rfl | rfl
                      · exact absurd rfl h10
                      · exact absurd rfl h16
                      · skip
                        rcases f3 x11 with rfl | rfl | rfl
                        · skip
                          rcases f3 x1 with rfl | rfl | rfl
                          · exact absurd rfl h4
                          · skip
                            rcases f3 x17 with rfl | rfl | rfl
                            · exact absurd rfl h47
                            · exact absurd rfl h5
                            · skip
                              rcases f3 x27 with rfl | rfl | rfl
                              · exact absurd rfl h55
                              · exact absurd rfl h7
                              · skip
                                rcases f3 x23 with rfl | rfl | rfl
                                · exact absurd rfl h35
                                · skip
                                  rcases f3 x20 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h46
                                    · exact absurd rfl h15
                                    · skip
                                      rcases f3 x8 with rfl | rfl | rfl
                                      · exact absurd rfl h26
                                      · exact absurd rfl h25
                                      · exact absurd rfl h24
                                  · exact absurd rfl h50
                                  · exact absurd rfl h18
                                · exact absurd rfl h53
                          · skip
                            rcases f3 x18 with rfl | rfl | rfl
                            · skip
                              rcases f3 x17 with rfl | rfl | rfl
                              · exact absurd rfl h47
                              · skip
                                rcases f3 x10 with rfl | rfl | rfl
                                · exact absurd rfl h31
                                · exact absurd rfl h30
                                · skip
                                  rcases f3 x22 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x25 with rfl | rfl | rfl
                                    · exact absurd rfl h52
                                    · skip
                                      rcases f3 x32 with rfl | rfl | rfl
                                      · exact absurd rfl h59
                                      · exact absurd rfl h61
                                      · exact absurd rfl h33
                                    · exact absurd rfl h1
                                  · exact absurd rfl h22
                                  · exact absurd rfl h32
                              · exact absurd rfl h5
                            · exact absurd rfl h48
                            · exact absurd rfl h6
                        · exact absurd rfl h36
                        · skip
                          rcases f3 x13 with rfl | rfl | rfl
                          · exact absurd rfl h41
                          · skip
                            rcases f3 x20 with rfl | rfl | rfl
                            · skip
                              rcases f3 x15 with rfl | rfl | rfl
                              · exact absurd rfl h46
                              · exact absurd rfl h15
                              · skip
                                rcases f3 x23 with rfl | rfl | rfl
                                · exact absurd rfl h50
                                · skip
                                  rcases f3 x8 with rfl | rfl | rfl
                                  · exact absurd rfl h26
                                  · exact absurd rfl h25
                                  · exact absurd rfl h24
                                · exact absurd rfl h35
                            · exact absurd rfl h40
                            · exact absurd rfl h18
                          · exact absurd rfl h34
                  · exact absurd rfl h17
                · exact absurd rfl h38
            · skip
              rcases f3 x6 with rfl | rfl | rfl
              · exact absurd rfl h20
              · exact absurd rfl h8
              · skip
                rcases f3 x19 with rfl | rfl | rfl
                · exact absurd rfl h49
                · exact absurd rfl h10
                · skip
                  rcases f3 x4 with rfl | rfl | rfl
                  · skip
                    rcases f3 x21 with rfl | rfl | rfl
                    · exact absurd rfl h17
                    · exact absurd rfl h11
                    · skip
                      rcases f3 x12 with rfl | rfl | rfl
                      · exact absurd rfl h39
                      · skip
                        rcases f3 x15 with rfl | rfl | rfl
                        · exact absurd rfl h15
                        · exact absurd rfl h37
                        · skip
                          rcases f3 x8 with rfl | rfl | rfl
                          · exact absurd rfl h26
                          · skip
                            rcases f3 x11 with rfl | rfl | rfl
                            · skip
                              rcases f3 x23 with rfl | rfl | rfl
                              · exact absurd rfl h35
                              · exact absurd rfl h25
                              · skip
                                rcases f3 x27 with rfl | rfl | rfl
                                · exact absurd rfl h55
                                · skip
                                  rcases f3 x1 with rfl | rfl | rfl
                                  · exact absurd rfl h4
                                  · exact absurd rfl h7
                                  · skip
                                    rcases f3 x18 with rfl | rfl | rfl
                                    · skip
                                      rcases f3 x17 with rfl | rfl | rfl
                                      · exact absurd rfl h47
                                      · skip
                                        rcases f3 x10 with rfl | rfl | rfl
                                        · exact absurd rfl h31
                                        · exact absurd rfl h30
                                        · skip
                                          rcases f3 x22 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x25 with rfl | rfl | rfl
                                            · exact absurd rfl h52
                                            · skip
                                              rcases f3 x32 with rfl | rfl | rfl
                                              · exact absurd rfl h59
                                              · exact absurd rfl h61
                                              · exact absurd rfl h33
                                            · exact absurd rfl h1
                                          · exact absurd rfl h22
                                          · exact absurd rfl h32
                                      · exact absurd rfl h5
                                    · exact absurd rfl h48
                                    · exact absurd rfl h6
                                · exact absurd rfl h53
                            · exact absurd rfl h36
                            · skip
                              rcases f3 x23 with rfl | rfl | rfl
                              · skip
                                rcases f3 x20 with rfl | rfl | rfl
                                · exact absurd rfl h50
                                · skip
                                  rcases f3 x13 with rfl | rfl | rfl
                                  · exact absurd rfl h41
                                  · exact absurd rfl h40
                                  · exact absurd rfl h34
                                · exact absurd rfl h46
                              · exact absurd rfl h25
                              · exact absurd rfl h35
                          · exact absurd rfl h24
                      · exact absurd rfl h38
                  · skip
                    rcases f3 x5 with rfl | rfl | rfl
                    · exact absurd rfl h19
                    · exact absurd rfl h14
                    · skip
                      rcases f3 x11 with rfl | rfl | rfl
                      · skip
                        rcases f3 x1 with rfl | rfl | rfl
                        · exact absurd rfl h4
                        · skip
                          rcases f3 x17 with rfl | rfl | rfl
                          · exact absurd rfl h47
                          · exact absurd rfl h5
                          · skip
                            rcases f3 x27 with rfl | rfl | rfl
                            · exact absurd rfl h55
                            · exact absurd rfl h7
                            · skip
                              rcases f3 x23 with rfl | rfl | rfl
                              · exact absurd rfl h35
                              · skip
                                rcases f3 x20 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x15 with rfl | rfl | rfl
                                  · exact absurd rfl h46
                                  · exact absurd rfl h15
                                  · skip
                                    rcases f3 x8 with rfl | rfl | rfl
                                    · exact absurd rfl h26
                                    · exact absurd rfl h25
                                    · exact absurd rfl h24
                                · exact absurd rfl h50
                                · exact absurd rfl h18
                              · exact absurd rfl h53
                        · skip
                          rcases f3 x18 with rfl | rfl | rfl
                          · skip
                            rcases f3 x17 with rfl | rfl | rfl
                            · exact absurd rfl h47
                            · skip
                              rcases f3 x10 with rfl | rfl | rfl
                              · exact absurd rfl h31
                              · exact absurd rfl h30
                              · skip
                                rcases f3 x22 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x25 with rfl | rfl | rfl
                                  · exact absurd rfl h52
                                  · skip
                                    rcases f3 x32 with rfl | rfl | rfl
                                    · exact absurd rfl h59
                                    · exact absurd rfl h61
                                    · exact absurd rfl h33
                                  · exact absurd rfl h1
                                · exact absurd rfl h22
                                · exact absurd rfl h32
                            · exact absurd rfl h5
                          · exact absurd rfl h48
                          · exact absurd rfl h6
                      · exact absurd rfl h36
                      · skip
                        rcases f3 x13 with rfl | rfl | rfl
                        · exact absurd rfl h41
                        · skip
                          rcases f3 x20 with rfl | rfl | rfl
                          · skip
                            rcases f3 x15 with rfl | rfl | rfl
                            · exact absurd rfl h46
                            · exact absurd rfl h15
                            · skip
                              rcases f3 x23 with rfl | rfl | rfl
                              · exact absurd rfl h50
                              · skip
                                rcases f3 x8 with rfl | rfl | rfl
                                · exact absurd rfl h26
                                · exact absurd rfl h25
                                · exact absurd rfl h24
                              · exact absurd rfl h35
                          · exact absurd rfl h40
                          · exact absurd rfl h18
                        · exact absurd rfl h34
                  · exact absurd rfl h16
            · exact absurd rfl h9
          · exact absurd rfl h29
      · exact absurd rfl h2
  · skip
    rcases f3 x22 with rfl | rfl | rfl
    · skip
      rcases f3 x10 with rfl | rfl | rfl
      · exact absurd rfl h32
      · skip
        rcases f3 x18 with rfl | rfl | rfl
        · skip
          rcases f3 x17 with rfl | rfl | rfl
          · exact absurd rfl h47
          · exact absurd rfl h30
          · skip
            rcases f3 x1 with rfl | rfl | rfl
            · exact absurd rfl h6
            · skip
              rcases f3 x11 with rfl | rfl | rfl
              · skip
                rcases f3 x27 with rfl | rfl | rfl
                · exact absurd rfl h55
                · exact absurd rfl h7
                · skip
                  rcases f3 x23 with rfl | rfl | rfl
                  · exact absurd rfl h35
                  · skip
                    rcases f3 x8 with rfl | rfl | rfl
                    · exact absurd rfl h26
                    · exact absurd rfl h25
                    · skip
                      rcases f3 x32 with rfl | rfl | rfl
                      · exact absurd rfl h59
                      · exact absurd rfl h33
                      · skip
                        rcases f3 x25 with rfl | rfl | rfl
                        · exact absurd rfl h52
                        · skip
                          rcases f3 x28 with rfl | rfl | rfl
                          · exact absurd rfl h56
                          · exact absurd rfl h60
                          · skip
                            rcases f3 x0 with rfl | rfl | rfl
                            · skip
                              rcases f3 x29 with rfl | rfl | rfl
                              · exact absurd rfl h3
                              · skip
                                rcases f3 x6 with rfl | rfl | rfl
                                · exact absurd rfl h20
                                · exact absurd rfl h21
                                · skip
                                  rcases f3 x2 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x9 with rfl | rfl | rfl
                                    · exact absurd rfl h9
                                    · exact absurd rfl h28
                                    · skip
                                      rcases f3 x26 with rfl | rfl | rfl
                                      · exact absurd rfl h2
                                      · skip
                                        rcases f3 x30 with rfl | rfl | rfl
                                        · exact absurd rfl h57
                                        · skip
                                          rcases f3 x21 with rfl | rfl | rfl
                                          · exact absurd rfl h11
                                          · exact absurd rfl h51
                                          · skip
                                            rcases f3 x12 with rfl | rfl | rfl
                                            · exact absurd rfl h39
                                            · skip
                                              rcases f3 x15 with rfl | rfl | rfl
                                              · skip
                                                rcases f3 x4 with rfl | rfl | rfl
                                                · exact absurd rfl h15
                                                · skip
                                                  rcases f3 x20 with rfl | rfl | rfl
                                                  · exact absurd rfl h46
                                                  · exact absurd rfl h50
                                                  · skip
                                                    rcases f3 x5 with rfl | rfl | rfl
                                                    · exact absurd rfl h19
                                                    · exact absurd rfl h14
                                                    · exact absurd rfl h18
                                                · exact absurd rfl h17
                                              · exact absurd rfl h37
                                              · exact absurd rfl h24
                                            · exact absurd rfl h38
                                        · exact absurd rfl h29
                                      · exact absurd rfl h27
                                  · skip
                                    rcases f3 x19 with rfl | rfl | rfl
                                    · exact absurd rfl h49
                                    · exact absurd rfl h10
                                    · skip
                                      rcases f3 x4 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · exact absurd rfl h15
                                        · skip
                                          rcases f3 x21 with rfl | rfl | rfl
                                          · exact absurd rfl h17
                                          · exact absurd rfl h11
                                          · skip
                                            rcases f3 x12 with rfl | rfl | rfl
                                            · exact absurd rfl h39
                                            · exact absurd rfl h37
                                            · exact absurd rfl h38
                                        · exact absurd rfl h24
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x20 with rfl | rfl | rfl
                                          · exact absurd rfl h46
                                          · exact absurd rfl h50
                                          · skip
                                            rcases f3 x5 with rfl | rfl | rfl
                                            · exact absurd rfl h19
                                            · exact absurd rfl h14
                                            · exact absurd rfl h18
                                        · exact absurd rfl h15
                                        · exact absurd rfl h24
                                      · exact absurd rfl h16
                                  · exact absurd rfl h8
                              · exact absurd rfl h62
                            · exact absurd rfl h0
                            · skip
                              rcases f3 x26 with rfl | rfl | rfl
                              · exact absurd rfl h54
                              · skip
                                rcases f3 x9 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x29 with rfl | rfl | rfl
                                  · exact absurd rfl h28
                                  · skip
                                    rcases f3 x6 with rfl | rfl | rfl
                                    · exact absurd rfl h20
                                    · exact absurd rfl h21
                                    · skip
                                      rcases f3 x2 with rfl | rfl | rfl
                                      · exact absurd rfl h9
                                      · skip
                                        rcases f3 x19 with rfl | rfl | rfl
                                        · exact absurd rfl h49
                                        · exact absurd rfl h10
                                        · skip
                                          rcases f3 x4 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x21 with rfl | rfl | rfl
                                              · exact absurd rfl h17
                                              · exact absurd rfl h11
                                              · skip
                                                rcases f3 x12 with rfl | rfl | rfl
                                                · exact absurd rfl h39
                                                · exact absurd rfl h37
                                                · exact absurd rfl h38
                                            · exact absurd rfl h24
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x20 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x5 with rfl | rfl | rfl
                                                · exact absurd rfl h19
                                                · exact absurd rfl h14
                                                · exact absurd rfl h18
                                            · exact absurd rfl h15
                                            · exact absurd rfl h24
                                          · exact absurd rfl h16
                                      · exact absurd rfl h8
                                  · exact absurd rfl h3
                                · exact absurd rfl h27
                                · skip
                                  rcases f3 x30 with rfl | rfl | rfl
                                  · exact absurd rfl h57
                                  · skip
                                    rcases f3 x2 with rfl | rfl | rfl
                                    · skip
                                      rcases f3 x21 with rfl | rfl | rfl
                                      · exact absurd rfl h11
                                      · exact absurd rfl h51
                                      · skip
                                        rcases f3 x12 with rfl | rfl | rfl
                                        · exact absurd rfl h39
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x4 with rfl | rfl | rfl
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x20 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x5 with rfl | rfl | rfl
                                                · exact absurd rfl h19
                                                · exact absurd rfl h14
                                                · exact absurd rfl h18
                                            · exact absurd rfl h17
                                          · exact absurd rfl h37
                                          · exact absurd rfl h24
                                        · exact absurd rfl h38
                                    · skip
                                      rcases f3 x6 with rfl | rfl | rfl
                                      · exact absurd rfl h20
                                      · exact absurd rfl h8
                                      · skip
                                        rcases f3 x19 with rfl | rfl | rfl
                                        · exact absurd rfl h49
                                        · exact absurd rfl h10
                                        · skip
                                          rcases f3 x4 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x21 with rfl | rfl | rfl
                                              · exact absurd rfl h17
                                              · exact absurd rfl h11
                                              · skip
                                                rcases f3 x12 with rfl | rfl | rfl
                                                · exact absurd rfl h39
                                                · exact absurd rfl h37
                                                · exact absurd rfl h38
                                            · exact absurd rfl h24
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x20 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x5 with rfl | rfl | rfl
                                                · exact absurd rfl h19
                                                · exact absurd rfl h14
                                                · exact absurd rfl h18
                                            · exact absurd rfl h15
                                            · exact absurd rfl h24
                                          · exact absurd rfl h16
                                    · exact absurd rfl h9
                                  · exact absurd rfl h29
                              · exact absurd rfl h2
                        · exact absurd rfl h61
                  · exact absurd rfl h53
              · exact absurd rfl h4
              · exact absurd rfl h36
            · exact absurd rfl h5
        · exact absurd rfl h31
        · exact absurd rfl h48
      · skip
        rcases f3 x17 with rfl | rfl | rfl
        · exact absurd rfl h47
        · skip
          rcases f3 x32 with rfl | rfl | rfl
          · exact absurd rfl h59
          · skip
            rcases f3 x25 with rfl | rfl | rfl
            · exact absurd rfl h52
            · exact absurd rfl h61
            · skip
              rcases f3 x0 with rfl | rfl | rfl
              · skip
                rcases f3 x28 with rfl | rfl | rfl
                · exact absurd rfl h56
                · skip
                  rcases f3 x29 with rfl | rfl | rfl
                  · exact absurd rfl h3
                  · exact absurd rfl h62
                  · skip
                    rcases f3 x6 with rfl | rfl | rfl
                    · exact absurd rfl h20
                    · skip
                      rcases f3 x1 with rfl | rfl | rfl
                      · skip
                        rcases f3 x11 with rfl | rfl | rfl
                        · exact absurd rfl h4
                        · skip
                          rcases f3 x18 with rfl | rfl | rfl
                          · exact absurd rfl h6
                          · skip
                            rcases f3 x13 with rfl | rfl | rfl
                            · exact absurd rfl h41
                            · exact absurd rfl h34
                            · skip
                              rcases f3 x14 with rfl | rfl | rfl
                              · exact absurd rfl h43
                              · exact absurd rfl h42
                              · skip
                                rcases f3 x2 with rfl | rfl | rfl
                                · skip
                                  rcases f3 x9 with rfl | rfl | rfl
                                  · exact absurd rfl h9
                                  · skip
                                    rcases f3 x26 with rfl | rfl | rfl
                                    · exact absurd rfl h2
                                    · exact absurd rfl h27
                                    · skip
                                      rcases f3 x30 with rfl | rfl | rfl
                                      · exact absurd rfl h57
                                      · exact absurd rfl h29
                                      · skip
                                        rcases f3 x21 with rfl | rfl | rfl
                                        · exact absurd rfl h11
                                        · skip
                                          rcases f3 x12 with rfl | rfl | rfl
                                          · exact absurd rfl h39
                                          · exact absurd rfl h38
                                          · skip
                                            rcases f3 x4 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x15 with rfl | rfl | rfl
                                              · exact absurd rfl h15
                                              · skip
                                                rcases f3 x20 with rfl | rfl | rfl
                                                · skip
                                                  rcases f3 x23 with rfl | rfl | rfl
                                                  · exact absurd rfl h50
                                                  · exact absurd rfl h35
                                                  · skip
                                                    rcases f3 x8 with rfl | rfl | rfl
                                                    · exact absurd rfl h26
                                                    · exact absurd rfl h24
                                                    · exact absurd rfl h25
                                                · exact absurd rfl h46
                                                · exact absurd rfl h40
                                              · exact absurd rfl h37
                                            · exact absurd rfl h17
                                            · skip
                                              rcases f3 x5 with rfl | rfl | rfl
                                              · exact absurd rfl h19
                                              · skip
                                                rcases f3 x20 with rfl | rfl | rfl
                                                · skip
                                                  rcases f3 x15 with rfl | rfl | rfl
                                                  · exact absurd rfl h46
                                                  · skip
                                                    rcases f3 x23 with rfl | rfl | rfl
                                                    · exact absurd rfl h50
                                                    · exact absurd rfl h35
                                                    · skip
                                                      rcases f3 x8 with rfl | rfl | rfl
                                                      · exact absurd rfl h26
                                                      · exact absurd rfl h24
                                                      · exact absurd rfl h25
                                                  · exact absurd rfl h15
                                                · exact absurd rfl h18
                                                · exact absurd rfl h40
                                              · exact absurd rfl h14
                                        · exact absurd rfl h51
                                  · exact absurd rfl h28
                                · exact absurd rfl h8
                                · skip
                                  rcases f3 x19 with rfl | rfl | rfl
                                  · exact absurd rfl h49
                                  · skip
                                    rcases f3 x4 with rfl | rfl | rfl
                                    · skip
                                      rcases f3 x21 with rfl | rfl | rfl
                                      · exact absurd rfl h17
                                      · skip
                                        rcases f3 x12 with rfl | rfl | rfl
                                        · exact absurd rfl h39
                                        · exact absurd rfl h38
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h15
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x23 with rfl | rfl | rfl
                                              · exact absurd rfl h50
                                              · exact absurd rfl h35
                                              · skip
                                                rcases f3 x8 with rfl | rfl | rfl
                                                · exact absurd rfl h26
                                                · exact absurd rfl h24
                                                · exact absurd rfl h25
                                            · exact absurd rfl h46
                                            · exact absurd rfl h40
                                          · exact absurd rfl h37
                                      · exact absurd rfl h11
                                    · exact absurd rfl h16
                                    · skip
                                      rcases f3 x5 with rfl | rfl | rfl
                                      · exact absurd rfl h19
                                      · skip
                                        rcases f3 x20 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h46
                                          · skip
                                            rcases f3 x23 with rfl | rfl | rfl
                                            · exact absurd rfl h50
                                            · exact absurd rfl h35
                                            · skip
                                              rcases f3 x8 with rfl | rfl | rfl
                                              · exact absurd rfl h26
                                              · exact absurd rfl h24
                                              · exact absurd rfl h25
                                          · exact absurd rfl h15
                                        · exact absurd rfl h18
                                        · exact absurd rfl h40
                                      · exact absurd rfl h14
                                  · exact absurd rfl h10
                          · exact absurd rfl h31
                        · exact absurd rfl h36
                      · exact absurd rfl h5
                      · skip
                        rcases f3 x27 with rfl | rfl | rfl
                        · exact absurd rfl h55
                        · skip
                          rcases f3 x2 with rfl | rfl | rfl
                          · skip
                            rcases f3 x9 with rfl | rfl | rfl
                            · exact absurd rfl h9
                            · skip
                              rcases f3 x26 with rfl | rfl | rfl
                              · exact absurd rfl h2
                              · exact absurd rfl h27
                              · skip
                                rcases f3 x30 with rfl | rfl | rfl
                                · exact absurd rfl h57
                                · exact absurd rfl h29
                                · skip
                                  rcases f3 x21 with rfl | rfl | rfl
                                  · exact absurd rfl h11
                                  · skip
                                    rcases f3 x12 with rfl | rfl | rfl
                                    · exact absurd rfl h39
                                    · exact absurd rfl h38
                                    · skip
                                      rcases f3 x4 with rfl | rfl | rfl
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · exact absurd rfl h15
                                        · skip
                                          rcases f3 x8 with rfl | rfl | rfl
                                          · exact absurd rfl h26
                                          · exact absurd rfl h24
                                          · skip
                                            rcases f3 x23 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x11 with rfl | rfl | rfl
                                              · exact absurd rfl h35
                                              · skip
                                                rcases f3 x20 with rfl | rfl | rfl
                                                · exact absurd rfl h50
                                                · exact absurd rfl h46
                                                · skip
                                                  rcases f3 x13 with rfl | rfl | rfl
                                                  · exact absurd rfl h41
                                                  · exact absurd rfl h34
                                                  · exact absurd rfl h40
                                              · exact absurd rfl h4
                                            · exact absurd rfl h53
                                            · exact absurd rfl h25
                                        · exact absurd rfl h37
                                      · exact absurd rfl h17
                                      · skip
                                        rcases f3 x5 with rfl | rfl | rfl
                                        · exact absurd rfl h19
                                        · skip
                                          rcases f3 x19 with rfl | rfl | rfl
                                          · exact absurd rfl h10
                                          · skip
                                            rcases f3 x11 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x23 with rfl | rfl | rfl
                                              · exact absurd rfl h35
                                              · exact absurd rfl h53
                                              · skip
                                                rcases f3 x20 with rfl | rfl | rfl
                                                · skip
                                                  rcases f3 x15 with rfl | rfl | rfl
                                                  · exact absurd rfl h46
                                                  · skip
                                                    rcases f3 x8 with rfl | rfl | rfl
                                                    · exact absurd rfl h26
                                                    · exact absurd rfl h24
                                                    · exact absurd rfl h25
                                                  · exact absurd rfl h15
                                                · exact absurd rfl h18
                                                · exact absurd rfl h50
                                            · skip
                                              rcases f3 x13 with rfl | rfl | rfl
                                              · exact absurd rfl h41
                                              · exact absurd rfl h34
                                              · skip
                                                rcases f3 x20 with rfl | rfl | rfl
                                                · skip
                                                  rcases f3 x15 with rfl | rfl | rfl
                                                  · exact absurd rfl h46
                                                  · skip
                                                    rcases f3 x23 with rfl | rfl | rfl
                                                    · exact absurd rfl h50
                                                    · exact absurd rfl h35
                                                    · skip
                                                      rcases f3 x8 with rfl | rfl | rfl
                                                      · exact absurd rfl h26
                                                      · exact absurd rfl h24
                                                      · exact absurd rfl h25
                                                  · exact absurd rfl h15
                                                · exact absurd rfl h18
                                                · exact absurd rfl h40
                                            · exact absurd rfl h4
                                          · exact absurd rfl h16
                                        · exact absurd rfl h14
                                  · exact absurd rfl h51
                            · exact absurd rfl h28
                          · exact absurd rfl h8
                          · skip
                            rcases f3 x19 with rfl | rfl | rfl
                            · exact absurd rfl h49
                            · skip
                              rcases f3 x4 with rfl | rfl | rfl
                              · skip
                                rcases f3 x21 with rfl | rfl | rfl
                                · exact absurd rfl h17
                                · skip
                                  rcases f3 x12 with rfl | rfl | rfl
                                  · exact absurd rfl h39
                                  · exact absurd rfl h38
                                  · skip
                                    rcases f3 x15 with rfl | rfl | rfl
                                    · exact absurd rfl h15
                                    · skip
                                      rcases f3 x8 with rfl | rfl | rfl
                                      · exact absurd rfl h26
                                      · exact absurd rfl h24
                                      · skip
                                        rcases f3 x23 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x11 with rfl | rfl | rfl
                                          · exact absurd rfl h35
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · exact absurd rfl h50
                                            · exact absurd rfl h46
                                            · skip
                                              rcases f3 x13 with rfl | rfl | rfl
                                              · exact absurd rfl h41
                                              · exact absurd rfl h34
                                              · exact absurd rfl h40
                                          · exact absurd rfl h4
                                        · exact absurd rfl h53
                                        · exact absurd rfl h25
                                    · exact absurd rfl h37
                                · exact absurd rfl h11
                              · exact absurd rfl h16
                              · skip
                                rcases f3 x5 with rfl | rfl | rfl
                                · exact absurd rfl h19
                                · skip
                                  rcases f3 x9 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x11 with rfl | rfl | rfl
                                    · skip
                                      rcases f3 x23 with rfl | rfl | rfl
                                      · exact absurd rfl h35
                                      · exact absurd rfl h53
                                      · skip
                                        rcases f3 x20 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h46
                                          · skip
                                            rcases f3 x8 with rfl | rfl | rfl
                                            · exact absurd rfl h26
                                            · exact absurd rfl h24
                                            · exact absurd rfl h25
                                          · exact absurd rfl h15
                                        · exact absurd rfl h18
                                        · exact absurd rfl h50
                                    · skip
                                      rcases f3 x13 with rfl | rfl | rfl
                                      · exact absurd rfl h41
                                      · exact absurd rfl h34
                                      · skip
                                        rcases f3 x20 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h46
                                          · skip
                                            rcases f3 x23 with rfl | rfl | rfl
                                            · exact absurd rfl h50
                                            · exact absurd rfl h35
                                            · skip
                                              rcases f3 x8 with rfl | rfl | rfl
                                              · exact absurd rfl h26
                                              · exact absurd rfl h24
                                              · exact absurd rfl h25
                                          · exact absurd rfl h15
                                        · exact absurd rfl h18
                                        · exact absurd rfl h40
                                    · exact absurd rfl h4
                                  · skip
                                    rcases f3 x26 with rfl | rfl | rfl
                                    · exact absurd rfl h2
                                    · exact absurd rfl h27
                                    · skip
                                      rcases f3 x30 with rfl | rfl | rfl
                                      · exact absurd rfl h57
                                      · exact absurd rfl h29
                                      · skip
                                        rcases f3 x11 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x23 with rfl | rfl | rfl
                                          · exact absurd rfl h35
                                          · exact absurd rfl h53
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x15 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · skip
                                                rcases f3 x8 with rfl | rfl | rfl
                                                · exact absurd rfl h26
                                                · exact absurd rfl h24
                                                · exact absurd rfl h25
                                              · exact absurd rfl h15
                                            · exact absurd rfl h18
                                            · exact absurd rfl h50
                                        · skip
                                          rcases f3 x13 with rfl | rfl | rfl
                                          · exact absurd rfl h41
                                          · exact absurd rfl h34
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x15 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · skip
                                                rcases f3 x23 with rfl | rfl | rfl
                                                · exact absurd rfl h50
                                                · exact absurd rfl h35
                                                · skip
                                                  rcases f3 x8 with rfl | rfl | rfl
                                                  · exact absurd rfl h26
                                                  · exact absurd rfl h24
                                                  · exact absurd rfl h25
                                              · exact absurd rfl h15
                                            · exact absurd rfl h18
                                            · exact absurd rfl h40
                                        · exact absurd rfl h4
                                  · exact absurd rfl h9
                                · exact absurd rfl h14
                            · exact absurd rfl h10
                        · exact absurd rfl h7
                    · exact absurd rfl h21
                · exact absurd rfl h60
              · exact absurd rfl h0
              · exact absurd rfl h1
          · exact absurd rfl h33
        · exact absurd rfl h30
    · exact absurd rfl h22
    · skip
      rcases f3 x14 with rfl | rfl | rfl
      · exact absurd rfl h44
      · skip
        rcases f3 x18 with rfl | rfl | rfl
        · skip
          rcases f3 x10 with rfl | rfl | rfl
          · exact absurd rfl h31
          · skip
            rcases f3 x17 with rfl | rfl | rfl
            · exact absurd rfl h47
            · exact absurd rfl h30
            · skip
              rcases f3 x1 with rfl | rfl | rfl
              · exact absurd rfl h6
              · skip
                rcases f3 x11 with rfl | rfl | rfl
                · skip
                  rcases f3 x27 with rfl | rfl | rfl
                  · exact absurd rfl h55
                  · exact absurd rfl h7
                  · skip
                    rcases f3 x23 with rfl | rfl | rfl
                    · exact absurd rfl h35
                    · skip
                      rcases f3 x8 with rfl | rfl | rfl
                      · exact absurd rfl h26
                      · exact absurd rfl h25
                      · skip
                        rcases f3 x32 with rfl | rfl | rfl
                        · exact absurd rfl h59
                        · exact absurd rfl h33
                        · skip
                          rcases f3 x0 with rfl | rfl | rfl
                          · skip
                            rcases f3 x25 with rfl | rfl | rfl
                            · exact absurd rfl h1
                            · skip
                              rcases f3 x28 with rfl | rfl | rfl
                              · exact absurd rfl h56
                              · exact absurd rfl h60
                              · skip
                                rcases f3 x29 with rfl | rfl | rfl
                                · exact absurd rfl h3
                                · skip
                                  rcases f3 x6 with rfl | rfl | rfl
                                  · exact absurd rfl h20
                                  · exact absurd rfl h21
                                  · skip
                                    rcases f3 x2 with rfl | rfl | rfl
                                    · skip
                                      rcases f3 x9 with rfl | rfl | rfl
                                      · exact absurd rfl h9
                                      · exact absurd rfl h28
                                      · skip
                                        rcases f3 x26 with rfl | rfl | rfl
                                        · exact absurd rfl h2
                                        · skip
                                          rcases f3 x30 with rfl | rfl | rfl
                                          · exact absurd rfl h57
                                          · skip
                                            rcases f3 x21 with rfl | rfl | rfl
                                            · exact absurd rfl h11
                                            · exact absurd rfl h51
                                            · skip
                                              rcases f3 x12 with rfl | rfl | rfl
                                              · exact absurd rfl h39
                                              · skip
                                                rcases f3 x15 with rfl | rfl | rfl
                                                · skip
                                                  rcases f3 x4 with rfl | rfl | rfl
                                                  · exact absurd rfl h15
                                                  · skip
                                                    rcases f3 x20 with rfl | rfl | rfl
                                                    · exact absurd rfl h46
                                                    · exact absurd rfl h50
                                                    · skip
                                                      rcases f3 x5 with rfl | rfl | rfl
                                                      · exact absurd rfl h19
                                                      · exact absurd rfl h14
                                                      · exact absurd rfl h18
                                                  · exact absurd rfl h17
                                                · exact absurd rfl h37
                                                · exact absurd rfl h24
                                              · exact absurd rfl h38
                                          · exact absurd rfl h29
                                        · exact absurd rfl h27
                                    · skip
                                      rcases f3 x19 with rfl | rfl | rfl
                                      · exact absurd rfl h49
                                      · exact absurd rfl h10
                                      · skip
                                        rcases f3 x4 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h15
                                          · skip
                                            rcases f3 x21 with rfl | rfl | rfl
                                            · exact absurd rfl h17
                                            · exact absurd rfl h11
                                            · skip
                                              rcases f3 x12 with rfl | rfl | rfl
                                              · exact absurd rfl h39
                                              · exact absurd rfl h37
                                              · exact absurd rfl h38
                                          · exact absurd rfl h24
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x5 with rfl | rfl | rfl
                                              · exact absurd rfl h19
                                              · exact absurd rfl h14
                                              · exact absurd rfl h18
                                          · exact absurd rfl h15
                                          · exact absurd rfl h24
                                        · exact absurd rfl h16
                                    · exact absurd rfl h8
                                · exact absurd rfl h62
                            · exact absurd rfl h52
                          · exact absurd rfl h0
                          · skip
                            rcases f3 x26 with rfl | rfl | rfl
                            · exact absurd rfl h54
                            · skip
                              rcases f3 x9 with rfl | rfl | rfl
                              · skip
                                rcases f3 x29 with rfl | rfl | rfl
                                · exact absurd rfl h28
                                · skip
                                  rcases f3 x6 with rfl | rfl | rfl
                                  · exact absurd rfl h20
                                  · exact absurd rfl h21
                                  · skip
                                    rcases f3 x2 with rfl | rfl | rfl
                                    · exact absurd rfl h9
                                    · skip
                                      rcases f3 x19 with rfl | rfl | rfl
                                      · exact absurd rfl h49
                                      · exact absurd rfl h10
                                      · skip
                                        rcases f3 x28 with rfl | rfl | rfl
                                        · exact absurd rfl h56
                                        · exact absurd rfl h62
                                        · skip
                                          rcases f3 x4 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · exact absurd rfl h15
                                            · skip
                                              rcases f3 x21 with rfl | rfl | rfl
                                              · exact absurd rfl h17
                                              · exact absurd rfl h11
                                              · skip
                                                rcases f3 x12 with rfl | rfl | rfl
                                                · exact absurd rfl h39
                                                · exact absurd rfl h37
                                                · exact absurd rfl h38
                                            · exact absurd rfl h24
                                          · skip
                                            rcases f3 x15 with rfl | rfl | rfl
                                            · skip
                                              rcases f3 x20 with rfl | rfl | rfl
                                              · exact absurd rfl h46
                                              · exact absurd rfl h50
                                              · skip
                                                rcases f3 x5 with rfl | rfl | rfl
                                                · exact absurd rfl h19
                                                · exact absurd rfl h14
                                                · exact absurd rfl h18
                                            · exact absurd rfl h15
                                            · exact absurd rfl h24
                                          · exact absurd rfl h16
                                    · exact absurd rfl h8
                                · exact absurd rfl h3
                              · exact absurd rfl h27
                              · skip
                                rcases f3 x30 with rfl | rfl | rfl
                                · exact absurd rfl h57
                                · skip
                                  rcases f3 x2 with rfl | rfl | rfl
                                  · skip
                                    rcases f3 x21 with rfl | rfl | rfl
                                    · exact absurd rfl h11
                                    · exact absurd rfl h51
                                    · skip
                                      rcases f3 x12 with rfl | rfl | rfl
                                      · exact absurd rfl h39
                                      · skip
                                        rcases f3 x15 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x4 with rfl | rfl | rfl
                                          · exact absurd rfl h15
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x5 with rfl | rfl | rfl
                                              · exact absurd rfl h19
                                              · exact absurd rfl h14
                                              · exact absurd rfl h18
                                          · exact absurd rfl h17
                                        · exact absurd rfl h37
                                        · exact absurd rfl h24
                                      · exact absurd rfl h38
                                  · skip
                                    rcases f3 x6 with rfl | rfl | rfl
                                    · exact absurd rfl h20
                                    · exact absurd rfl h8
                                    · skip
                                      rcases f3 x19 with rfl | rfl | rfl
                                      · exact absurd rfl h49
                                      · exact absurd rfl h10
                                      · skip
                                        rcases f3 x4 with rfl | rfl | rfl
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · exact absurd rfl h15
                                          · skip
                                            rcases f3 x21 with rfl | rfl | rfl
                                            · exact absurd rfl h17
                                            · exact absurd rfl h11
                                            · skip
                                              rcases f3 x12 with rfl | rfl | rfl
                                              · exact absurd rfl h39
                                              · exact absurd rfl h37
                                              · exact absurd rfl h38
                                          · exact absurd rfl h24
                                        · skip
                                          rcases f3 x15 with rfl | rfl | rfl
                                          · skip
                                            rcases f3 x20 with rfl | rfl | rfl
                                            · exact absurd rfl h46
                                            · exact absurd rfl h50
                                            · skip
                                              rcases f3 x5 with rfl | rfl | rfl
                                              · exact absurd rfl h19
                                              · exact absurd rfl h14
                                              · exact absurd rfl h18
                                          · exact absurd rfl h15
                                          · exact absurd rfl h24
                                        · exact absurd rfl h16
                                  · exact absurd rfl h9
                                · exact absurd rfl h29
                            · exact absurd rfl h2
                    · exact absurd rfl h53
                · exact absurd rfl h4
                · exact absurd rfl h36
              · exact absurd rfl h5
          · exact absurd rfl h32
        · exact absurd rfl h42
        · exact absurd rfl h48
      · exact absurd rfl h43

end PEqualNP.Outside.L_lib_27395_aux

open PEqualNP.Outside.L_lib_27395_aux in
theorem PEqualNP.Outside.L_lib_27395 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 25), (0, 26), (0, 29), (1, 11), (1, 17), (1, 18), (1, 27), (2, 6), (2, 9), (2, 19), (2, 21), (3, 15), (3, 16), (4, 5), (4, 15), (4, 19), (4, 21), (5, 20), (5, 24), (6, 24), (6, 29), (7, 22), (7, 24), (8, 15), (8, 23), (8, 24), (9, 26), (9, 29), (9, 30), (10, 17), (10, 18), (10, 22), (10, 32), (11, 13), (11, 23), (11, 31), (12, 15), (12, 21), (12, 24), (13, 20), (13, 24), (14, 18), (14, 22), (14, 24), (15, 16), (15, 20), (17, 24), (18, 31), (19, 24), (20, 23), (21, 30), (22, 25), (23, 27), (24, 26), (24, 27), (24, 28), (24, 30), (24, 31), (24, 32), (25, 28), (25, 32), (28, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hne : col 24 ≠ col 7 := fun q => h (7, 24) (by simp) q.symm
  exact main (fun v => g (col 24) (col 7) (col v)) (g_a _ _) (g_b _ _ hne)
    (fun e he => g_inj _ _ _ _ hne (h e he))
