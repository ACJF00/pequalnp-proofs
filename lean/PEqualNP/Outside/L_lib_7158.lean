import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7158_aux

def N : Nat := (382943659 : Nat) + (2865983774 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def P : Fin 14 → Nat := ![0, 5, 14, 22, 25, 26, 28, 33, 34, 36, 40, 45, 48, 59]

def W : Fin 14 → Fin 14 → Nat :=
  ![![0, 4, 12, 18, 24, 24, 24, 32, 32, 32, 32, 41, 32, 58],
  ![4, 0, 15, 21, 29, 31, 29, 37, 39, 37, 41, 37, 53, 53],
  ![12, 15, 0, 30, 31, 30, 30, 47, 42, 38, 42, 47, 62, 62],
  ![18, 21, 30, 0, 31, 30, 30, 53, 50, 38, 62, 62, 50, 62],
  ![24, 29, 31, 31, 0, 27, 29, 41, 58, 60, 56, 41, 56, 27],
  ![24, 31, 30, 30, 27, 0, 30, 58, 58, 62, 58, 62, 58, 58],
  ![24, 29, 30, 30, 29, 30, 0, 60, 62, 60, 60, 60, 60, 62],
  ![32, 37, 47, 53, 41, 58, 60, 0, 32, 37, 41, 41, 32, 51],
  ![32, 39, 42, 50, 58, 58, 62, 32, 0, 38, 42, 47, 50, 58],
  ![32, 37, 38, 38, 60, 62, 60, 37, 38, 0, 32, 37, 32, 62],
  ![32, 41, 42, 62, 56, 58, 60, 41, 42, 32, 0, 41, 56, 58],
  ![41, 37, 47, 62, 41, 62, 60, 41, 47, 37, 41, 0, 60, 47],
  ![32, 53, 62, 50, 56, 58, 60, 32, 50, 32, 56, 60, 0, 58],
  ![58, 53, 62, 62, 27, 58, 62, 51, 58, 62, 58, 47, 58, 0]]

def p (j : Fin 14) : Fin 6 → Bool := fun i => (P j).testBit i

def q (j k : Fin 14) : Fin 6 → Bool := fun i => (W j k).testBit i

theorem code_eq (x : Fin 6 → Bool) : code x =
    (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
    (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [code, Fin.sum_univ_six]

theorem D2 : ∀ j : Fin 14, N.testBit (code (p j)) = true := by
  intro j; rw [code_eq]; revert j; decide

theorem D1a : ∀ j k : Fin 14, j ≠ k → ∀ i : Fin 6, p j i = p k i → q j k i = p j i := by
  decide

theorem D1b : ∀ j k : Fin 14, j ≠ k → N.testBit (code (q j k)) = false := by
  intro j k; rw [code_eq]; revert j k; decide

theorem cov (cube : Fin 6 → Fin 3) (j k : Fin 14) (hjk : j ≠ k)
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

end PEqualNP.Outside.L_lib_7158_aux

open PEqualNP.Outside.L_lib_7158_aux in
theorem PEqualNP.Outside.L_lib_7158 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((382943659 : Nat) + (2865983774 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, hcard, hcov⟩
  have hc : ∀ x : Fin 6 → Bool, (N.testBit (PEqualNP.Outside.L_lib_7158_aux.code x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
    hcov
  have hex : ∀ j : Fin 14, ∃ cube ∈ cover, ∀ i : Fin 6,
      cube i = (2 : Fin 3) ∨ cube i = (if p j i then 1 else 0) := fun j => (hc (p j)).mp (D2 j)
  choose g hg hgc using hex
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin 14)) := by
    intro j _ k _ hjk
    by_contra hne
    have h1 := cov (g j) j k hne (hgc j) (by rw [hjk]; exact hgc k)
    have h2 := (hc (q j k)).mpr ⟨g j, hg j, h1⟩
    rw [D1b j k hne] at h2
    exact Bool.false_ne_true h2
  have := Finset.card_le_card_of_injOn g (fun j _ => hg j) hinj
  simp at this
  omega
