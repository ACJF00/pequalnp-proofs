import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.Outside.L_lib_7136_aux

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def M : Nat := (750643538 : Nat) + (664324424 : Nat) * 4294967296

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i

def P : Fin 14 → Nat := ![1, 4, 8, 11, 13, 16, 21, 26, 35, 46, 52, 55, 56, 61]

def W : Fin 14 → Fin 14 → Nat := ![
![0, 5, 9, 9, 9, 17, 17, 25, 33, 45, 53, 53, 49, 53],
![5, 0, 12, 12, 12, 0, 5, 30, 39, 44, 36, 54, 60, 60],
![9, 12, 0, 10, 12, 24, 28, 24, 42, 44, 60, 63, 24, 60],
![9, 12, 10, 0, 9, 25, 31, 10, 3, 42, 63, 63, 59, 63],
![9, 12, 12, 9, 0, 28, 5, 31, 45, 45, 60, 63, 60, 45],
![17, 0, 24, 25, 28, 0, 17, 24, 50, 62, 48, 54, 48, 60],
![17, 5, 28, 31, 5, 17, 0, 31, 53, 63, 53, 53, 60, 53],
![25, 30, 24, 10, 31, 24, 31, 0, 59, 62, 62, 63, 24, 63],
![33, 39, 42, 3, 45, 50, 53, 59, 0, 42, 54, 39, 59, 63],
![45, 44, 44, 42, 45, 62, 63, 62, 42, 0, 62, 63, 62, 63],
![53, 36, 60, 63, 60, 48, 53, 62, 54, 62, 0, 54, 60, 60],
![53, 54, 63, 63, 63, 54, 53, 63, 39, 63, 54, 0, 63, 63],
![49, 60, 24, 59, 60, 48, 60, 24, 59, 62, 60, 63, 0, 60],
![53, 60, 60, 63, 45, 60, 53, 63, 63, 63, 60, 63, 60, 0]]

def covers (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem hP : ∀ j : Fin 14, M.testBit (code (pt (P j))) = true := by decide

theorem hW : ∀ j k : Fin 14, j ≠ k → M.testBit (code (pt (W j k))) = false := by decide

theorem hagree : ∀ j k : Fin 14, j ≠ k → ∀ i : Fin 6,
    pt (P j) i = pt (P k) i → pt (W j k) i = pt (P j) i := by decide

theorem key (c : Fin 6 → Fin 3) (j k : Fin 14) (hjk : j ≠ k)
    (h1 : covers c (pt (P j))) (h2 : covers c (pt (P k))) : covers c (pt (W j k)) := by
  intro i
  by_cases hi : pt (P j) i = pt (P k) i
  · rw [hagree j k hjk i hi]; exact h1 i
  · rcases h1 i with h | h
    · exact Or.inl h
    · rcases h2 i with h' | h'
      · exact Or.inl h'
      · exfalso
        have e := h.symm.trans h'
        revert e hi
        cases pt (P j) i <;> cases pt (P k) i <;> decide

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, M.testBit (code x) = true ↔ ∃ c ∈ cover, covers c x) :
    14 ≤ cover.card := by
  have hex : ∀ j : Fin 14, ∃ c ∈ cover, covers c (pt (P j)) := fun j => (hiff _).1 (hP j)
  choose f hf hcov using hex
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hc := key (f j) j k hne (hcov j) (hjk ▸ hcov k)
    have ht := (hiff _).2 ⟨f j, hf j, hc⟩
    rw [hW j k hne] at ht
    exact absurd ht (by decide)
  have hsub : Finset.univ.image f ⊆ cover := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨j, rfl⟩ := hc
    exact hf j
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at h1
  simpa using h1

end PEqualNP.Outside.L_lib_7136_aux

theorem PEqualNP.Outside.L_lib_7136 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((750643538 : Nat) + (664324424 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_7136_aux.main cover hiff
  omega
