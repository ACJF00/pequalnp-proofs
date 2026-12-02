import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7120_aux

def NN : Nat := (909900634 : Nat) + (4150269814 : Nat) * 4294967296

def P : Fin 15 → Nat := ![8, 11, 14, 16, 19, 25, 26, 28, 33, 34, 36, 53, 54, 56, 63]

def W : Fin 15 → Fin 15 → Nat :=
  ![![0, 10, 10, 24, 27, 24, 24, 24, 32, 32, 32, 52, 52, 24, 59],
    ![10, 0, 10, 27, 27, 27, 27, 31, 43, 43, 47, 59, 59, 59, 59],
    ![10, 10, 0, 30, 31, 31, 30, 30, 47, 46, 46, 55, 46, 46, 47],
    ![24, 27, 30, 0, 18, 24, 24, 24, 49, 50, 52, 52, 52, 48, 59],
    ![27, 27, 31, 18, 0, 27, 27, 31, 51, 51, 55, 55, 55, 59, 59],
    ![24, 27, 31, 24, 27, 0, 27, 24, 49, 59, 52, 49, 59, 24, 59],
    ![24, 27, 30, 24, 27, 27, 0, 30, 59, 50, 52, 59, 50, 24, 59],
    ![24, 31, 30, 24, 31, 24, 30, 0, 52, 52, 52, 52, 52, 24, 31],
    ![32, 43, 47, 49, 51, 49, 59, 52, 0, 35, 32, 49, 55, 49, 59],
    ![32, 43, 46, 50, 51, 59, 50, 52, 35, 0, 32, 55, 50, 50, 59],
    ![32, 47, 46, 52, 55, 52, 52, 52, 32, 32, 0, 52, 52, 52, 55],
    ![52, 59, 55, 52, 55, 49, 59, 52, 49, 55, 52, 0, 55, 52, 55],
    ![52, 59, 46, 52, 55, 59, 50, 52, 55, 50, 52, 55, 0, 52, 55],
    ![24, 59, 46, 48, 59, 24, 24, 24, 49, 50, 52, 52, 52, 0, 59],
    ![59, 59, 47, 59, 59, 59, 59, 31, 59, 59, 55, 55, 55, 59, 0]]

def dec (a : Nat) : Fin 6 → Bool := fun i => Nat.testBit a i

def code' (x : Fin 6 → Bool) : Nat :=
  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +
  (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)

theorem code_eq (x : Fin 6 → Bool) :
    (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = code' x := by
  rw [Fin.sum_univ_six]; rfl

set_option maxRecDepth 100000 in
theorem hP : ∀ j : Fin 15, Nat.testBit NN (code' (dec (P j))) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hW : ∀ j k : Fin 15, j ≠ k → Nat.testBit NN (code' (dec (W j k))) = false ∧
    ∀ i : Fin 6, dec (P j) i = dec (P k) i → dec (W j k) i = dec (P j) i := by
  decide

end PEqualNP.Outside.L_lib_7120_aux

open PEqualNP.Outside.L_lib_7120_aux in
theorem PEqualNP.Outside.L_lib_7120 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((909900634 : Nat) + (4150269814 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hx⟩ := h
  have hx' : ∀ x : Fin 6 → Bool, Nat.testBit NN (code' x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
    intro x
    rw [← code_eq]
    exact hx x
  have hc : ∀ j : Fin 15, ∃ c ∈ cover, ∀ i : Fin 6,
      c i = (2 : Fin 3) ∨ c i = (if dec (P j) i then 1 else 0) := fun j => (hx' _).1 (hP j)
  choose c hcm hcc using hc
  have inj : ∀ j k : Fin 15, c j = c k → j = k := by
    intro j k e
    by_contra hne
    obtain ⟨hf, hagree⟩ := hW j k hne
    have hin : ∃ cube ∈ cover, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if dec (W j k) i then 1 else 0) := by
      refine ⟨c j, hcm j, fun i => ?_⟩
      rcases hcc j i with h1 | h1
      · exact Or.inl h1
      rcases hcc k i with h2 | h2
      · left; rw [e]; exact h2
      right
      have hb : dec (P j) i = dec (P k) i := by
        rw [e] at h1
        rw [h1] at h2
        revert h2
        cases dec (P j) i <;> cases dec (P k) i <;> decide
      rw [hagree i hb]
      exact h1
    rw [(hx' _).2 hin] at hf
    exact Bool.noConfusion hf
  have hle : (Finset.univ : Finset (Fin 15)).card ≤ cover.card := by
    apply Finset.card_le_card_of_injOn c
    · intro j _; exact hcm j
    · intro j _ k _ e; exact inj j k e
  simp at hle
  omega
