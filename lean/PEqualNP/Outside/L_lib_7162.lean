import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7162_aux

def N : Nat := (658967806 : Nat) + (1807115402 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def P : Fin 15 → Nat := ![4, 11, 22, 26, 29, 35, 42, 45, 49, 50, 52, 55, 56, 59, 62]

def W : Fin 15 → Fin 15 → Nat :=
  ![![0, 0, 20, 0, 12, 0, 0, 12, 0, 0, 20, 20, 0, 0, 12],
  ![0, 0, 14, 27, 9, 43, 43, 9, 9, 19, 0, 15, 8, 27, 14],
  ![20, 14, 0, 30, 20, 19, 14, 12, 19, 54, 20, 23, 20, 19, 30],
  ![0, 27, 30, 0, 27, 19, 58, 8, 19, 58, 20, 19, 58, 27, 30],
  ![12, 9, 20, 27, 0, 9, 8, 13, 21, 19, 20, 21, 28, 27, 28],
  ![0, 43, 19, 19, 9, 0, 34, 37, 51, 34, 32, 51, 32, 43, 34],
  ![0, 43, 14, 58, 8, 34, 0, 40, 32, 34, 32, 34, 40, 43, 58],
  ![12, 9, 12, 8, 13, 37, 40, 0, 37, 32, 36, 37, 40, 41, 44],
  ![0, 9, 19, 19, 21, 51, 32, 37, 0, 48, 48, 51, 48, 51, 48],
  ![0, 19, 54, 58, 19, 34, 34, 32, 48, 0, 48, 51, 48, 51, 54],
  ![20, 0, 20, 20, 20, 32, 32, 36, 48, 48, 0, 54, 48, 48, 54],
  ![20, 15, 23, 19, 21, 51, 34, 37, 51, 51, 54, 0, 48, 51, 54],
  ![0, 8, 20, 58, 28, 32, 40, 40, 48, 48, 48, 48, 0, 58, 58],
  ![0, 27, 19, 27, 27, 43, 43, 41, 51, 51, 48, 51, 58, 0, 58],
  ![12, 14, 30, 30, 28, 34, 58, 44, 48, 54, 54, 54, 58, 58, 0]]

def p (j : Fin 15) : Fin 6 → Bool := fun i => (P j).testBit i

def q (j k : Fin 15) : Fin 6 → Bool := fun i => (W j k).testBit i

theorem code_eq (x : Fin 6 → Bool) : code x =
    (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
    (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [code, Fin.sum_univ_six]

theorem D2 : ∀ j : Fin 15, N.testBit (code (p j)) = true := by
  intro j; rw [code_eq]; revert j; decide

theorem D1a : ∀ j k : Fin 15, j ≠ k → ∀ i : Fin 6, p j i = p k i → q j k i = p j i := by
  decide

theorem D1b : ∀ j k : Fin 15, j ≠ k → N.testBit (code (q j k)) = false := by
  intro j k; rw [code_eq]; revert j k; decide

theorem cov (cube : Fin 6 → Fin 3) (j k : Fin 15) (hjk : j ≠ k)
    (hj : ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if p j i then 1 else 0))
    (hk : ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if p k i then 1 else 0)) :
    ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if q j k i then 1 else 0) := by
  intro i
  by_cases e : p j i = p k i
  · rw [D1a j k hjk i e]; exact hj i
  · left
    rcases hj i with h1 | h1
    · exact h1
    rcases hk i with h2 | h2
    · exact h2
    exfalso
    rw [h1] at h2
    revert e h2
    cases p j i <;> cases p k i <;> decide

end PEqualNP.Outside.L_lib_7162_aux

open PEqualNP.Outside.L_lib_7162_aux in
theorem PEqualNP.Outside.L_lib_7162 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((658967806 : Nat) + (1807115402 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, hcard, hcov⟩
  have hc : ∀ x : Fin 6 → Bool, (N.testBit (PEqualNP.Outside.L_lib_7162_aux.code x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
    hcov
  have hex : ∀ j : Fin 15, ∃ cube ∈ cover, ∀ i : Fin 6,
      cube i = (2 : Fin 3) ∨ cube i = (if p j i then 1 else 0) := fun j => (hc (p j)).mp (D2 j)
  choose g hg hgc using hex
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin 15)) := by
    intro j _ k _ hjk
    by_contra hne
    have h1 := cov (g j) j k hne (hgc j) (by rw [hjk]; exact hgc k)
    have h2 := (hc (q j k)).mpr ⟨g j, hg j, h1⟩
    rw [D1b j k hne] at h2
    exact Bool.false_ne_true h2
  have := Finset.card_le_card_of_injOn g (fun j _ => hg j) hinj
  simp at this
  omega
