import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7118_aux

def K : Nat := (3628272402 : Nat) + (2798902441 : Nat) * 4294967296

def F (x : Fin 6 → Bool) : Bool :=
  Nat.testBit K (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

def Pl : List Nat := [1, 4, 8, 11, 16, 22, 28, 31, 32, 35, 37, 42, 44, 52, 55, 57]

def Wl : List Nat := [0, 5, 0, 3, 0, 23, 29, 29, 33, 33, 33, 41, 45, 53, 53, 41, 5, 0, 12, 15, 20, 20, 20, 29, 36, 38, 36, 40, 36, 36, 53, 60, 0, 12, 0, 10, 24, 26, 24, 29, 40, 41, 45, 40, 40, 60, 62, 56, 3, 15, 10, 0, 26, 26, 29, 15, 41, 3, 45, 10, 45, 62, 59, 59, 0, 20, 24, 26, 0, 20, 24, 29, 0, 51, 53, 56, 60, 20, 53, 56, 23, 20, 26, 26, 20, 0, 20, 23, 50, 51, 53, 62, 62, 20, 23, 62, 29, 20, 24, 29, 24, 20, 0, 29, 60, 62, 60, 62, 60, 60, 62, 60, 29, 29, 29, 15, 29, 23, 29, 0, 62, 59, 53, 62, 62, 62, 23, 59, 33, 36, 40, 41, 0, 50, 60, 62, 0, 34, 36, 40, 40, 36, 53, 56, 33, 38, 41, 3, 51, 51, 62, 59, 34, 0, 33, 34, 45, 53, 51, 59, 33, 36, 45, 45, 53, 53, 60, 53, 36, 33, 0, 45, 45, 53, 53, 53, 41, 40, 40, 10, 56, 62, 62, 62, 40, 34, 45, 0, 40, 62, 62, 59, 45, 36, 40, 45, 60, 62, 60, 62, 40, 45, 45, 40, 0, 60, 62, 60, 53, 36, 60, 62, 20, 20, 60, 62, 36, 53, 53, 62, 60, 0, 53, 60, 53, 53, 62, 59, 53, 23, 62, 23, 53, 51, 53, 62, 62, 53, 0, 59, 41, 60, 56, 59, 56, 62, 60, 59, 56, 59, 53, 59, 60, 60, 59, 0]

def pt (j : Fin 16) : Fin 6 → Bool := fun i => Nat.testBit (Pl.getD j.val 0) i.val

def wp (j k : Fin 16) : Fin 6 → Bool := fun i => Nat.testBit (Wl.getD (j.val * 16 + k.val) 0) i.val

set_option maxRecDepth 100000 in
theorem hP : ∀ j : Fin 16, F (pt j) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hW : ∀ j k : Fin 16, j ≠ k →
    F (wp j k) = false ∧ ∀ i : Fin 6, (wp j k i = pt j i ∨ wp j k i = pt k i) := by decide

end PEqualNP.Outside.L_lib_7118_aux

open PEqualNP.Outside.L_lib_7118_aux in
theorem PEqualNP.Outside.L_lib_7118 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3628272402 : Nat) + (2798902441 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hc : ∀ j : Fin 16, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if pt j i then 1 else 0) :=
    fun j => (hcov (pt j)).1 (hP j)
  choose c hcin hccov using hc
  have inj : Function.Injective c := by
    intro j k hjk
    by_contra hne
    obtain ⟨hf, hspan⟩ := hW j k hne
    have hT : F (wp j k) = true := (hcov (wp j k)).2 ⟨c j, hcin j, fun i => by
      rcases hccov j i with h1 | h1
      · exact Or.inl h1
      · rcases hccov k i with h2 | h2
        · left; rw [hjk]; exact h2
        · right
          rcases hspan i with h3 | h3
          · rw [h3]; exact h1
          · rw [h3, hjk]; exact h2⟩
    rw [hf] at hT
    exact Bool.false_ne_true hT
  have h16 := Finset.card_le_card_of_injOn c (s := (Finset.univ : Finset (Fin 16)))
    (fun j _ => hcin j) (fun a _ b _ hab => inj hab)
  simp at h16
  omega
