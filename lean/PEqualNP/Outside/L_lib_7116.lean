import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7116_aux

def pts : Fin 14 -> Nat := ![1, 2, 4, 7, 11, 13, 21, 35, 38, 42, 49, 50, 59, 60]

def fbt : Fin 14 -> Fin 14 -> Nat := ![![0, 3, 5, 5, 9, 9, 17, 3, 39, 43, 17, 51, 51, 52],
    ![3, 0, 6, 6, 3, 9, 22, 34, 34, 34, 51, 34, 58, 58],
    ![5, 6, 0, 6, 9, 5, 20, 39, 6, 46, 52, 52, 58, 52],
    ![5, 6, 6, 0, 3, 5, 5, 39, 39, 47, 55, 55, 55, 55],
    ![9, 3, 9, 3, 0, 9, 31, 43, 47, 43, 51, 58, 43, 58],
    ![9, 9, 5, 5, 9, 0, 29, 47, 47, 47, 45, 58, 47, 45],
    ![17, 22, 20, 5, 31, 29, 0, 55, 55, 58, 17, 55, 55, 52],
    ![3, 34, 39, 39, 43, 47, 55, 0, 39, 43, 51, 51, 51, 58],
    ![39, 34, 6, 39, 47, 47, 55, 39, 0, 46, 55, 34, 58, 52],
    ![43, 34, 46, 47, 43, 47, 58, 43, 46, 0, 58, 58, 58, 58],
    ![17, 51, 52, 55, 51, 45, 17, 51, 55, 58, 0, 51, 51, 52],
    ![51, 34, 52, 55, 58, 58, 55, 51, 34, 58, 51, 0, 58, 58],
    ![51, 58, 58, 55, 43, 47, 55, 51, 58, 58, 51, 58, 0, 58],
    ![52, 58, 52, 55, 58, 45, 52, 58, 52, 58, 52, 58, 58, 0]]

def P (j : Fin 14) : Fin 6 -> Bool := fun i => Nat.testBit (pts j) i

def F (j k : Fin 14) : Fin 6 -> Bool := fun i => Nat.testBit (fbt j k) i

set_option maxRecDepth 100000 in
theorem hP : ∀ j : Fin 14, Nat.testBit ((144768407 : Nat) + (4217832795 : Nat) * 4294967296)
    (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hF : ∀ j k : Fin 14, j ≠ k → (∀ i, F j k i = P j i ∨ F j k i = P k i) ∧
    Nat.testBit ((144768407 : Nat) + (4217832795 : Nat) * 4294967296)
    (∑ i : Fin 6, if F j k i then 2 ^ (i : Nat) else 0) = false := by decide

theorem memf (cube : Fin 6 -> Fin 3) (a b f : Fin 6 -> Bool)
    (ha : ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if a i then 1 else 0))
    (hf : ∀ i, f i = a i ∨ f i = b i)
    (hb : ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if b i then 1 else 0)) :
    ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if f i then 1 else 0) := by
  intro i
  rcases hf i with h | h
  · rw [h]; exact ha i
  · rw [h]; exact hb i

end PEqualNP.Outside.L_lib_7116_aux

open PEqualNP.Outside.L_lib_7116_aux in
theorem PEqualNP.Outside.L_lib_7116 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((144768407 : Nat) + (4217832795 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hx⟩ := h
  have hmem : ∀ j : Fin 14, ∃ cube ∈ cover, ∀ i : Fin 6,
      cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) := fun j => (hx (P j)).1 (hP j)
  choose g hg hgx using hmem
  have inj : Function.Injective g := by
    intro j k hjk
    by_contra hne
    obtain ⟨h1, h2⟩ := hF j k hne
    have hk := hgx k
    rw [← hjk] at hk
    have hm := memf (g j) (P j) (P k) (F j k) (hgx j) h1 hk
    have := (hx (F j k)).2 ⟨g j, hg j, hm⟩
    rw [h2] at this
    exact Bool.false_ne_true this
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hc
    exact hg j
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj] at h1
  simp at h1
  omega
