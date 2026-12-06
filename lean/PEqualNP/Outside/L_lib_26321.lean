import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26321_aux

theorem third (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwx : w ≠ x) (hwy : w ≠ y) : w = z := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  rcases z with ⟨z, hz⟩
  rcases w with ⟨w, hw⟩
  simp only [ne_eq, Fin.mk.injEq] at *
  omega

end PEqualNP.Outside.L_lib_26321_aux

open PEqualNP.Outside.L_lib_26321_aux in
theorem PEqualNP.Outside.L_lib_26321 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 8), (1, 9), (2, 3), (2, 5), (2, 6), (3, 6), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e02 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e07 : col 0 ≠ col 7 := h (0, 7) (by simp)
  have e08 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e12 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have e13 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e15 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e18 : col 1 ≠ col 8 := h (1, 8) (by simp)
  have e19 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have e23 : col 2 ≠ col 3 := h (2, 3) (by simp)
  have e25 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have e26 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have e36 : col 3 ≠ col 6 := h (3, 6) (by simp)
  have e39 : col 3 ≠ col 9 := h (3, 9) (by simp)
  have e46 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have e47 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have e48 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have e57 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have e89 : col 8 ≠ col 9 := h (8, 9) (by simp)
  have h5 : col 5 = col 3 := third _ _ _ _ e12 e13 e23 (Ne.symm e15) (Ne.symm e25)
  have h6 : col 6 = col 1 :=
    third _ _ _ _ e23 (Ne.symm e12) (Ne.symm e13) (Ne.symm e26) (Ne.symm e36)
  have h9 : col 9 = col 2 :=
    third _ _ _ _ e13 e12 (Ne.symm e23) (Ne.symm e19) (Ne.symm e39)
  have h8 : col 8 = col 3 :=
    third _ _ _ _ e12 e13 e23 (Ne.symm e18) (by rw [← h9]; exact e89)
  have h0 : col 0 = col 1 :=
    third _ _ _ _ e23 (Ne.symm e12) (Ne.symm e13) e02 (by rw [← h8]; exact e08)
  have h7 : col 7 = col 2 :=
    third _ _ _ _ e13 e12 (Ne.symm e23) (by rw [← h0]; exact Ne.symm e07)
      (by rw [← h5]; exact Ne.symm e57)
  have h4 : col 4 = col 3 :=
    third _ _ _ _ e12 e13 e23 (by rw [← h6]; exact e46) (by rw [← h7]; exact e47)
  exact e48 (h4.trans h8.symm)
