import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7160_aux

def code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def F (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (code x)

def dec (j : Nat) : Fin 6 → Bool := fun i => Nat.testBit j i

def P : Fin 15 → Nat := ![2, 7, 11, 13, 19, 21, 24, 30, 32, 44, 47, 49, 55, 58, 61]

def R : Fin 15 → Fin 15 → Nat := ![
    ![0, 3, 3, 3, 3, 3, 26, 6, 34, 4, 3, 3, 3, 26, 3],
    ![3, 0, 3, 5, 3, 5, 3, 6, 3, 4, 15, 3, 23, 3, 5],
    ![3, 3, 0, 15, 3, 3, 25, 14, 3, 14, 15, 3, 3, 26, 15],
    ![3, 5, 15, 0, 3, 5, 25, 14, 4, 45, 15, 5, 5, 14, 29],
    ![3, 3, 3, 3, 0, 17, 17, 22, 3, 3, 3, 17, 23, 26, 17],
    ![3, 5, 3, 5, 17, 0, 17, 22, 4, 4, 5, 17, 23, 17, 29],
    ![26, 3, 25, 25, 17, 17, 0, 26, 40, 28, 14, 17, 17, 26, 25],
    ![6, 6, 14, 14, 22, 22, 26, 0, 4, 14, 14, 17, 22, 26, 28],
    ![34, 3, 3, 4, 3, 4, 40, 4, 0, 40, 34, 48, 34, 34, 37],
    ![4, 4, 14, 45, 3, 4, 28, 14, 40, 0, 45, 37, 37, 40, 45],
    ![3, 15, 15, 15, 3, 5, 14, 14, 34, 45, 0, 35, 39, 46, 45],
    ![3, 3, 3, 5, 17, 17, 17, 17, 48, 37, 35, 0, 51, 48, 53],
    ![3, 23, 3, 5, 23, 23, 17, 22, 34, 37, 39, 51, 0, 50, 53],
    ![26, 3, 26, 14, 26, 17, 26, 26, 34, 40, 46, 48, 50, 0, 59],
    ![3, 5, 15, 29, 17, 29, 25, 28, 37, 45, 45, 53, 53, 59, 0]]

theorem ptrue : ∀ a : Fin 15, F (dec (P a)) = true := by decide

theorem rfalse : ∀ a b : Fin 15, a ≠ b → F (dec (R a b)) = false := by decide

theorem rspan : ∀ a b : Fin 15, a ≠ b →
    ∀ i : Fin 6, dec (P a) i = dec (P b) i → dec (R a b) i = dec (P a) i := by decide

theorem bit_inj (u v : Bool) (h : ((if u then 1 else 0) : Fin 3) = (if v then 1 else 0)) :
    u = v := by
  revert h; cases u <;> cases v <;> decide

end PEqualNP.Outside.L_lib_7160_aux

open PEqualNP.Outside.L_lib_7160_aux in
theorem PEqualNP.Outside.L_lib_7160 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hf⟩ := h
  have hf' : ∀ x : Fin 6 → Bool, (F x = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
    fun x => hf x
  have hc : ∀ a : Fin 15, ∃ c ∈ cover,
      ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if dec (P a) i then 1 else 0) :=
    fun a => (hf' (dec (P a))).1 (ptrue a)
  choose g hg hgc using hc
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hsub : ∀ i : Fin 6, g a i = (2 : Fin 3) ∨ g a i = (if dec (R a b) i then 1 else 0) := by
      intro i
      rcases hgc a i with h | h
      · exact Or.inl h
      · rcases hgc b i with h' | h'
        · left; rw [hab]; exact h'
        · right
          have heq : dec (P a) i = dec (P b) i := by
            rw [← hab, h] at h'
            exact bit_inj _ _ h'
          rw [h, rspan a b hne i heq]
    have h3 := (hf' (dec (R a b))).2 ⟨g a, hg a, hsub⟩
    rw [rfalse a b hne] at h3
    exact absurd h3 (by decide)
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 15))) g
    (fun a _ => hg a) inj.injOn
  simp at this
  omega
