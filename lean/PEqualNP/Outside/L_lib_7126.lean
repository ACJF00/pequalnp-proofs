import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7126_aux

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def NN : Nat := (3639190990 : Nat) + (2354031361 : Nat) * 4294967296

def pc : Fin 14 → Nat := ![1, 2, 8, 13, 16, 19, 21, 22, 28, 32, 41, 49, 58, 63]
def wc : Fin 14 → Fin 14 → Nat := ![![1, 0, 9, 9, 17, 17, 17, 20, 29, 33, 33, 33, 57, 61], ![0, 2, 0, 14, 18, 18, 20, 18, 26, 34, 42, 35, 42, 62], ![9, 0, 8, 12, 24, 26, 29, 26, 24, 0, 9, 57, 56, 62], ![9, 14, 12, 13, 29, 29, 29, 29, 29, 44, 9, 61, 62, 61], ![17, 18, 24, 29, 16, 18, 20, 20, 24, 0, 57, 17, 56, 62], ![17, 18, 26, 29, 18, 19, 17, 18, 29, 35, 57, 17, 26, 55], ![17, 20, 29, 29, 20, 17, 21, 20, 29, 53, 61, 53, 62, 61], ![20, 18, 26, 29, 20, 18, 20, 22, 20, 52, 62, 55, 62, 62], ![29, 26, 24, 29, 24, 29, 29, 20, 28, 60, 61, 61, 62, 62], ![33, 34, 0, 44, 0, 35, 53, 52, 60, 32, 33, 33, 56, 62], ![33, 42, 9, 9, 57, 57, 61, 62, 61, 33, 41, 57, 57, 61], ![33, 35, 57, 61, 17, 17, 53, 55, 61, 33, 57, 49, 57, 61], ![57, 42, 56, 62, 56, 26, 62, 62, 62, 56, 57, 57, 58, 62], ![61, 62, 62, 61, 62, 55, 61, 62, 62, 62, 61, 61, 62, 63]]

def P (j : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (pc j) i
def W (j k : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (wc j k) i

set_option maxRecDepth 100000 in
theorem hA : ∀ j : Fin 14, Nat.testBit NN (code (P j)) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hB : ∀ j k : Fin 14, j ≠ k → Nat.testBit NN (code (W j k)) = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hC : ∀ j k : Fin 14, ∀ i : Fin 6, W j k i = P j i ∨ W j k i = P k i := by decide

theorem cov (c : Fin 6 → Fin 3) (x y z : Fin 6 → Bool) (hz : ∀ i, z i = x i ∨ z i = y i)
    (hx : ∀ i, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0))
    (hy : ∀ i, c i = (2 : Fin 3) ∨ c i = (if y i then 1 else 0)) :
    ∀ i, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases hz i with h | h <;> rw [h]
  · exact hx i
  · exact hy i

end PEqualNP.Outside.L_lib_7126_aux

open PEqualNP.Outside.L_lib_7126_aux in
theorem PEqualNP.Outside.L_lib_7126 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3639190990 : Nat) + (2354031361 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hx⟩ := h
  have hcov : ∀ j : Fin 14, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P j i then 1 else 0) :=
    fun j => (hx (P j)).1 (hA j)
  choose f hf hfc using hcov
  have inj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hk' : ∀ i : Fin 6, f j i = (2 : Fin 3) ∨ f j i = (if P k i then 1 else 0) := by
      rw [hjk]; exact hfc k
    have h1 := cov (f j) (P j) (P k) (W j k) (hC j k) (hfc j) hk'
    have h2 : Nat.testBit NN (code (W j k)) = true := (hx (W j k)).2 ⟨f j, hf j, h1⟩
    rw [hB j k hne] at h2
    exact Bool.false_ne_true h2
  have h14 : (Finset.univ.image f).card = 14 := by
    rw [Finset.card_image_of_injective _ inj]; simp
  have hsub : Finset.univ.image f ⊆ cover := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf j
  have := Finset.card_le_card hsub
  omega
