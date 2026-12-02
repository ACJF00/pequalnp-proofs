import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7124_aux

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def NN : Nat := 3039021796 + 198491622 * 4294967296

def dec (c : Nat) : Fin 6 → Bool := fun i => c.testBit i

def cov (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

theorem code_dec : ∀ c : Fin 64, code (dec c.val) = c.val := by
  simp only [code, dec, Fin.sum_univ_six]
  decide

theorem code_dec' (c : Nat) (h : c < 64) : code (dec c) = c := code_dec ⟨c, h⟩

def P : Fin 17 → Nat := ![2, 9, 14, 16, 21, 26, 28, 31, 33, 42, 44, 47, 50, 52, 55, 56, 59]

def W : Fin 17 → Fin 17 → Nat := ![![0, 0, 10, 0, 0, 10, 0, 3, 0, 10, 0, 3, 18, 0, 3, 0, 3],
  ![0, 0, 8, 0, 1, 8, 8, 13, 1, 8, 8, 13, 0, 0, 1, 8, 25],
  ![10, 8, 0, 0, 4, 10, 12, 30, 0, 10, 12, 46, 10, 4, 22, 8, 10],
  ![0, 0, 0, 0, 20, 18, 20, 18, 0, 0, 0, 0, 18, 20, 18, 48, 18],
  ![0, 1, 4, 20, 0, 18, 20, 23, 1, 0, 4, 13, 18, 20, 23, 20, 19],
  ![10, 8, 10, 18, 18, 0, 30, 27, 0, 10, 8, 10, 18, 18, 18, 58, 27],
  ![0, 8, 12, 20, 20, 30, 0, 30, 0, 8, 12, 12, 18, 20, 20, 60, 25],
  ![3, 13, 30, 18, 23, 27, 30, 0, 1, 10, 12, 63, 18, 20, 23, 25, 27],
  ![0, 1, 0, 0, 1, 0, 0, 1, 0, 32, 32, 35, 32, 32, 35, 32, 35],
  ![10, 8, 10, 0, 0, 10, 8, 10, 32, 0, 46, 46, 58, 32, 35, 58, 58],
  ![0, 8, 12, 0, 4, 8, 12, 12, 32, 46, 0, 46, 32, 36, 36, 60, 41],
  ![3, 13, 46, 0, 13, 10, 12, 63, 35, 46, 46, 0, 35, 36, 63, 41, 63],
  ![18, 0, 10, 18, 18, 18, 18, 18, 32, 58, 32, 35, 0, 48, 51, 48, 51],
  ![0, 0, 4, 20, 20, 18, 20, 20, 32, 32, 36, 36, 48, 0, 53, 48, 48],
  ![3, 1, 22, 18, 23, 18, 20, 23, 35, 35, 36, 63, 51, 53, 0, 48, 51],
  ![0, 8, 8, 48, 20, 58, 60, 25, 32, 58, 60, 41, 48, 48, 48, 0, 58],
  ![3, 25, 10, 18, 19, 27, 25, 27, 35, 58, 41, 63, 51, 48, 51, 58, 0]]

theorem Ptrue : ∀ j : Fin 17, NN.testBit (P j) = true := by decide

theorem Plt : ∀ j : Fin 17, P j < 64 := by decide

theorem Wlt : ∀ j k : Fin 17, W j k < 64 := by decide

theorem Wfalse : ∀ j k : Fin 17, j ≠ k → NN.testBit (W j k) = false := by decide

theorem Wagree : ∀ j k : Fin 17, j ≠ k → ∀ i : Fin 6,
    (P j).testBit i = (P k).testBit i → (W j k).testBit i = (P j).testBit i := by decide

theorem cov_mid (c : Fin 6 → Fin 3) (a b w : Fin 6 → Bool)
    (h : ∀ i, a i = b i → w i = a i) (ha : cov c a) (hb : cov c b) : cov c w := by
  intro i
  rcases ha i with h1 | h1
  · exact Or.inl h1
  rcases hb i with h2 | h2
  · exact Or.inl h2
  right
  have hab : a i = b i := by
    have h3 := h1.symm.trans h2
    revert h3
    cases a i <;> cases b i <;> decide
  rw [h i hab, h1]

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, (NN.testBit (code x) = true ↔ ∃ cube ∈ cover, cov cube x)) :
    17 ≤ cover.card := by
  have hex : ∀ j : Fin 17, ∃ cube ∈ cover, cov cube (dec (P j)) := by
    intro j
    apply (hiff _).1
    rw [code_dec' _ (Plt j)]
    exact Ptrue j
  choose g hg hgc using hex
  have hinj : Function.Injective g := by
    intro j k hjk
    by_contra hne
    have hk : cov (g j) (dec (P k)) := by rw [hjk]; exact hgc k
    have hw : cov (g j) (dec (W j k)) :=
      cov_mid _ _ _ _ (fun i hi => Wagree j k hne i hi) (hgc j) hk
    have h4 := (hiff _).2 ⟨g j, hg j, hw⟩
    rw [code_dec' _ (Wlt j k), Wfalse j k hne] at h4
    exact absurd h4 (by decide)
  have h1 : Finset.univ.image g ⊆ cover := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨j, rfl⟩ := hc
    exact hg j
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ hinj] at h2
  simpa using h2

end PEqualNP.Outside.L_lib_7124_aux

theorem PEqualNP.Outside.L_lib_7124 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3039021796 : Nat) + (198491622 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_7124_aux.main cover hiff
  omega
