import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27601_aux
theorem fin3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
theorem norm3 : ∀ x y : Fin 3, x ≠ y → ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ f x = 0 ∧ f y = 1 := by decide
end PEqualNP.Outside.L_lib_27601_aux

open PEqualNP.Outside.L_lib_27601_aux in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27601 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 20), (0, 24), (0, 28), (1, 3), (1, 4), (1, 12), (1, 40), (2, 23), (2, 27), (2, 34), (2, 43), (3, 29), (3, 36), (3, 47), (4, 15), (4, 42), (5, 7), (5, 15), (5, 31), (6, 13), (6, 23), (6, 38), (6, 48), (7, 13), (7, 23), (7, 34), (8, 20), (8, 26), (8, 44), (8, 49), (9, 15), (9, 39), (9, 44), (10, 15), (10, 38), (11, 13), (11, 21), (11, 35), (11, 48), (12, 25), (12, 47), (13, 31), (14, 15), (14, 21), (14, 39), (15, 16), (15, 17), (15, 27), (15, 28), (15, 33), (15, 34), (15, 37), (15, 41), (16, 32), (16, 45), (17, 26), (17, 44), (18, 22), (18, 39), (18, 44), (18, 49), (19, 25), (19, 40), (19, 47), (20, 32), (20, 43), (21, 30), (21, 33), (22, 30), (22, 45), (22, 46), (23, 24), (24, 38), (24, 43), (25, 29), (25, 36), (25, 45), (25, 46), (26, 27), (26, 43), (28, 32), (29, 42), (30, 35), (30, 39), (31, 35), (31, 37), (32, 49), (33, 48), (35, 46), (36, 40), (37, 46), (38, 41), (40, 42), (41, 48), (42, 47), (45, 49)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e1 : col 0 ≠ col 20 := h (0, 20) (by simp)
  have e2 : col 0 ≠ col 24 := h (0, 24) (by simp)
  have e3 : col 0 ≠ col 28 := h (0, 28) (by simp)
  have e4 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e5 : col 1 ≠ col 4 := h (1, 4) (by simp)
  have e6 : col 1 ≠ col 12 := h (1, 12) (by simp)
  have e7 : col 1 ≠ col 40 := h (1, 40) (by simp)
  have e8 : col 2 ≠ col 23 := h (2, 23) (by simp)
  have e9 : col 2 ≠ col 27 := h (2, 27) (by simp)
  have e10 : col 2 ≠ col 34 := h (2, 34) (by simp)
  have e11 : col 2 ≠ col 43 := h (2, 43) (by simp)
  have e12 : col 3 ≠ col 29 := h (3, 29) (by simp)
  have e13 : col 3 ≠ col 36 := h (3, 36) (by simp)
  have e14 : col 3 ≠ col 47 := h (3, 47) (by simp)
  have e15 : col 4 ≠ col 15 := h (4, 15) (by simp)
  have e16 : col 4 ≠ col 42 := h (4, 42) (by simp)
  have e17 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have e18 : col 5 ≠ col 15 := h (5, 15) (by simp)
  have e19 : col 5 ≠ col 31 := h (5, 31) (by simp)
  have e20 : col 6 ≠ col 13 := h (6, 13) (by simp)
  have e21 : col 6 ≠ col 23 := h (6, 23) (by simp)
  have e22 : col 6 ≠ col 38 := h (6, 38) (by simp)
  have e23 : col 6 ≠ col 48 := h (6, 48) (by simp)
  have e24 : col 7 ≠ col 13 := h (7, 13) (by simp)
  have e25 : col 7 ≠ col 23 := h (7, 23) (by simp)
  have e26 : col 7 ≠ col 34 := h (7, 34) (by simp)
  have e27 : col 8 ≠ col 20 := h (8, 20) (by simp)
  have e28 : col 8 ≠ col 26 := h (8, 26) (by simp)
  have e29 : col 8 ≠ col 44 := h (8, 44) (by simp)
  have e30 : col 8 ≠ col 49 := h (8, 49) (by simp)
  have e31 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have e32 : col 9 ≠ col 39 := h (9, 39) (by simp)
  have e33 : col 9 ≠ col 44 := h (9, 44) (by simp)
  have e34 : col 10 ≠ col 15 := h (10, 15) (by simp)
  have e35 : col 10 ≠ col 38 := h (10, 38) (by simp)
  have e36 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have e37 : col 11 ≠ col 21 := h (11, 21) (by simp)
  have e38 : col 11 ≠ col 35 := h (11, 35) (by simp)
  have e39 : col 11 ≠ col 48 := h (11, 48) (by simp)
  have e40 : col 12 ≠ col 25 := h (12, 25) (by simp)
  have e41 : col 12 ≠ col 47 := h (12, 47) (by simp)
  have e42 : col 13 ≠ col 31 := h (13, 31) (by simp)
  have e43 : col 14 ≠ col 15 := h (14, 15) (by simp)
  have e44 : col 14 ≠ col 21 := h (14, 21) (by simp)
  have e45 : col 14 ≠ col 39 := h (14, 39) (by simp)
  have e46 : col 15 ≠ col 16 := h (15, 16) (by simp)
  have e47 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e48 : col 15 ≠ col 27 := h (15, 27) (by simp)
  have e49 : col 15 ≠ col 28 := h (15, 28) (by simp)
  have e50 : col 15 ≠ col 33 := h (15, 33) (by simp)
  have e51 : col 15 ≠ col 34 := h (15, 34) (by simp)
  have e52 : col 15 ≠ col 37 := h (15, 37) (by simp)
  have e53 : col 15 ≠ col 41 := h (15, 41) (by simp)
  have e54 : col 16 ≠ col 32 := h (16, 32) (by simp)
  have e55 : col 16 ≠ col 45 := h (16, 45) (by simp)
  have e56 : col 17 ≠ col 26 := h (17, 26) (by simp)
  have e57 : col 17 ≠ col 44 := h (17, 44) (by simp)
  have e58 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have e59 : col 18 ≠ col 39 := h (18, 39) (by simp)
  have e60 : col 18 ≠ col 44 := h (18, 44) (by simp)
  have e61 : col 18 ≠ col 49 := h (18, 49) (by simp)
  have e62 : col 19 ≠ col 25 := h (19, 25) (by simp)
  have e63 : col 19 ≠ col 40 := h (19, 40) (by simp)
  have e64 : col 19 ≠ col 47 := h (19, 47) (by simp)
  have e65 : col 20 ≠ col 32 := h (20, 32) (by simp)
  have e66 : col 20 ≠ col 43 := h (20, 43) (by simp)
  have e67 : col 21 ≠ col 30 := h (21, 30) (by simp)
  have e68 : col 21 ≠ col 33 := h (21, 33) (by simp)
  have e69 : col 22 ≠ col 30 := h (22, 30) (by simp)
  have e70 : col 22 ≠ col 45 := h (22, 45) (by simp)
  have e71 : col 22 ≠ col 46 := h (22, 46) (by simp)
  have e72 : col 23 ≠ col 24 := h (23, 24) (by simp)
  have e73 : col 24 ≠ col 38 := h (24, 38) (by simp)
  have e74 : col 24 ≠ col 43 := h (24, 43) (by simp)
  have e75 : col 25 ≠ col 29 := h (25, 29) (by simp)
  have e76 : col 25 ≠ col 36 := h (25, 36) (by simp)
  have e77 : col 25 ≠ col 45 := h (25, 45) (by simp)
  have e78 : col 25 ≠ col 46 := h (25, 46) (by simp)
  have e79 : col 26 ≠ col 27 := h (26, 27) (by simp)
  have e80 : col 26 ≠ col 43 := h (26, 43) (by simp)
  have e81 : col 28 ≠ col 32 := h (28, 32) (by simp)
  have e82 : col 29 ≠ col 42 := h (29, 42) (by simp)
  have e83 : col 30 ≠ col 35 := h (30, 35) (by simp)
  have e84 : col 30 ≠ col 39 := h (30, 39) (by simp)
  have e85 : col 31 ≠ col 35 := h (31, 35) (by simp)
  have e86 : col 31 ≠ col 37 := h (31, 37) (by simp)
  have e87 : col 32 ≠ col 49 := h (32, 49) (by simp)
  have e88 : col 33 ≠ col 48 := h (33, 48) (by simp)
  have e89 : col 35 ≠ col 46 := h (35, 46) (by simp)
  have e90 : col 36 ≠ col 40 := h (36, 40) (by simp)
  have e91 : col 37 ≠ col 46 := h (37, 46) (by simp)
  have e92 : col 38 ≠ col 41 := h (38, 41) (by simp)
  have e93 : col 40 ≠ col 42 := h (40, 42) (by simp)
  have e94 : col 41 ≠ col 48 := h (41, 48) (by simp)
  have e95 : col 42 ≠ col 47 := h (42, 47) (by simp)
  have e96 : col 45 ≠ col 49 := h (45, 49) (by simp)
  clear h
  generalize col 0 = c0 at *
  generalize col 1 = c1 at *
  generalize col 2 = c2 at *
  generalize col 3 = c3 at *
  generalize col 4 = c4 at *
  generalize col 5 = c5 at *
  generalize col 6 = c6 at *
  generalize col 7 = c7 at *
  generalize col 8 = c8 at *
  generalize col 9 = c9 at *
  generalize col 10 = c10 at *
  generalize col 11 = c11 at *
  generalize col 12 = c12 at *
  generalize col 13 = c13 at *
  generalize col 14 = c14 at *
  generalize col 15 = c15 at *
  generalize col 16 = c16 at *
  generalize col 17 = c17 at *
  generalize col 18 = c18 at *
  generalize col 19 = c19 at *
  generalize col 20 = c20 at *
  generalize col 21 = c21 at *
  generalize col 22 = c22 at *
  generalize col 23 = c23 at *
  generalize col 24 = c24 at *
  generalize col 25 = c25 at *
  generalize col 26 = c26 at *
  generalize col 27 = c27 at *
  generalize col 28 = c28 at *
  generalize col 29 = c29 at *
  generalize col 30 = c30 at *
  generalize col 31 = c31 at *
  generalize col 32 = c32 at *
  generalize col 33 = c33 at *
  generalize col 34 = c34 at *
  generalize col 35 = c35 at *
  generalize col 36 = c36 at *
  generalize col 37 = c37 at *
  generalize col 38 = c38 at *
  generalize col 39 = c39 at *
  generalize col 40 = c40 at *
  generalize col 41 = c41 at *
  generalize col 42 = c42 at *
  generalize col 43 = c43 at *
  generalize col 44 = c44 at *
  generalize col 45 = c45 at *
  generalize col 46 = c46 at *
  generalize col 47 = c47 at *
  generalize col 48 = c48 at *
  generalize col 49 = c49 at *
  clear col
  have k : c4 = c25 := by
    by_contra hne
    rcases fin3 c25 with h | h | h <;> subst h <;> try contradiction
    · skip
      rcases fin3 c1 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 c1 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 c1 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c12 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c47 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 c3 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 c29 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c36 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c40 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c19 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c42 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 c47 with h | h | h <;> subst h <;> contradiction
  subst k
  obtain ⟨f, hf, h1, h2⟩ := norm3 c10 c15 (by assumption)
  replace e0 := hf.ne e0
  replace e1 := hf.ne e1
  replace e2 := hf.ne e2
  replace e3 := hf.ne e3
  clear e4
  clear e5
  clear e6
  clear e7
  replace e8 := hf.ne e8
  replace e9 := hf.ne e9
  replace e10 := hf.ne e10
  replace e11 := hf.ne e11
  clear e12
  clear e13
  clear e14
  replace e15 := hf.ne e15
  clear e16
  replace e17 := hf.ne e17
  replace e18 := hf.ne e18
  replace e19 := hf.ne e19
  replace e20 := hf.ne e20
  replace e21 := hf.ne e21
  replace e22 := hf.ne e22
  replace e23 := hf.ne e23
  replace e24 := hf.ne e24
  replace e25 := hf.ne e25
  replace e26 := hf.ne e26
  replace e27 := hf.ne e27
  replace e28 := hf.ne e28
  replace e29 := hf.ne e29
  replace e30 := hf.ne e30
  replace e31 := hf.ne e31
  replace e32 := hf.ne e32
  replace e33 := hf.ne e33
  replace e34 := hf.ne e34
  replace e35 := hf.ne e35
  replace e36 := hf.ne e36
  replace e37 := hf.ne e37
  replace e38 := hf.ne e38
  replace e39 := hf.ne e39
  clear e40
  clear e41
  replace e42 := hf.ne e42
  replace e43 := hf.ne e43
  replace e44 := hf.ne e44
  replace e45 := hf.ne e45
  replace e46 := hf.ne e46
  replace e47 := hf.ne e47
  replace e48 := hf.ne e48
  replace e49 := hf.ne e49
  replace e50 := hf.ne e50
  replace e51 := hf.ne e51
  replace e52 := hf.ne e52
  replace e53 := hf.ne e53
  replace e54 := hf.ne e54
  replace e55 := hf.ne e55
  replace e56 := hf.ne e56
  replace e57 := hf.ne e57
  replace e58 := hf.ne e58
  replace e59 := hf.ne e59
  replace e60 := hf.ne e60
  replace e61 := hf.ne e61
  clear e62
  clear e63
  clear e64
  replace e65 := hf.ne e65
  replace e66 := hf.ne e66
  replace e67 := hf.ne e67
  replace e68 := hf.ne e68
  replace e69 := hf.ne e69
  replace e70 := hf.ne e70
  replace e71 := hf.ne e71
  replace e72 := hf.ne e72
  replace e73 := hf.ne e73
  replace e74 := hf.ne e74
  clear e75
  clear e76
  replace e77 := hf.ne e77
  replace e78 := hf.ne e78
  replace e79 := hf.ne e79
  replace e80 := hf.ne e80
  replace e81 := hf.ne e81
  clear e82
  replace e83 := hf.ne e83
  replace e84 := hf.ne e84
  replace e85 := hf.ne e85
  replace e86 := hf.ne e86
  replace e87 := hf.ne e87
  replace e88 := hf.ne e88
  replace e89 := hf.ne e89
  clear e90
  replace e91 := hf.ne e91
  replace e92 := hf.ne e92
  clear e93
  replace e94 := hf.ne e94
  clear e95
  replace e96 := hf.ne e96
  generalize f c0 = d0 at *
  generalize f c2 = d2 at *
  generalize f c4 = d4 at *
  generalize f c5 = d5 at *
  generalize f c6 = d6 at *
  generalize f c7 = d7 at *
  generalize f c8 = d8 at *
  generalize f c9 = d9 at *
  generalize f c10 = d10 at *
  generalize f c11 = d11 at *
  generalize f c13 = d13 at *
  generalize f c14 = d14 at *
  generalize f c15 = d15 at *
  generalize f c16 = d16 at *
  generalize f c17 = d17 at *
  generalize f c18 = d18 at *
  generalize f c20 = d20 at *
  generalize f c21 = d21 at *
  generalize f c22 = d22 at *
  generalize f c23 = d23 at *
  generalize f c24 = d24 at *
  generalize f c26 = d26 at *
  generalize f c27 = d27 at *
  generalize f c28 = d28 at *
  generalize f c30 = d30 at *
  generalize f c31 = d31 at *
  generalize f c32 = d32 at *
  generalize f c33 = d33 at *
  generalize f c34 = d34 at *
  generalize f c35 = d35 at *
  generalize f c37 = d37 at *
  generalize f c38 = d38 at *
  generalize f c39 = d39 at *
  generalize f c41 = d41 at *
  generalize f c43 = d43 at *
  generalize f c44 = d44 at *
  generalize f c45 = d45 at *
  generalize f c46 = d46 at *
  generalize f c48 = d48 at *
  generalize f c49 = d49 at *
  subst h1 h2
  rcases fin3 d24 with h | h | h <;> subst h <;> try contradiction
  · skip
    rcases fin3 d2 with h | h | h <;> subst h <;> try contradiction
    · skip
      rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d28 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                · skip
                  rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                · skip
                  rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                · skip
                  rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d28 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d41 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
                · skip
                  rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
                · skip
                  rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
                  rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
  · skip
    rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d41 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
    · skip
      rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d2 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
  · skip
    rcases fin3 d0 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d38 with h | h | h <;> subst h <;> try contradiction
    rcases fin3 d2 with h | h | h <;> subst h <;> try contradiction
    · skip
      rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d23 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d43 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d26 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
    · skip
      rcases fin3 d27 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d34 with h | h | h <;> subst h <;> try contradiction
      rcases fin3 d8 with h | h | h <;> subst h <;> try contradiction
      · skip
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              · skip
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
              · skip
                rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
                rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d28 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d44 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d32 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d17 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d44 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d9 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d13 with h | h | h <;> subst h <;> try contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d49 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> contradiction
            · skip
              rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
              rcases fin3 d46 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d48 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d5 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d31 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d37 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d22 with h | h | h <;> subst h <;> try contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d18 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d4 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d45 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d16 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d49 with h | h | h <;> subst h <;> contradiction
          · skip
            rcases fin3 d46 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d35 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d11 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d30 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d21 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d14 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d33 with h | h | h <;> subst h <;> try contradiction
            rcases fin3 d39 with h | h | h <;> subst h <;> contradiction
        · skip
          rcases fin3 d6 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d7 with h | h | h <;> subst h <;> try contradiction
          rcases fin3 d23 with h | h | h <;> subst h <;> contradiction
      · skip
        rcases fin3 d20 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d26 with h | h | h <;> subst h <;> try contradiction
        rcases fin3 d43 with h | h | h <;> subst h <;> contradiction
