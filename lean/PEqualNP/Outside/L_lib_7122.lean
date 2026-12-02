import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7122_aux

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def NN : Nat := 713871487 + 3852969930 * 4294967296

def dec (c : Nat) : Fin 6 → Bool := fun i => c.testBit i

def cov (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)

theorem code_dec : ∀ c : Fin 64, code (dec c.val) = c.val := by
  simp only [code, dec, Fin.sum_univ_six]
  decide

theorem code_dec' (c : Nat) (h : c < 64) : code (dec c) = c := code_dec ⟨c, h⟩

def P : Fin 14 → Nat := ![0, 12, 15, 18, 23, 27, 29, 33, 38, 40, 45, 48, 53, 62]

def W : Fin 14 → Fin 14 → Nat := ![![0, 8, 7, 16, 7, 8, 8, 32, 32, 8, 8, 16, 16, 8],
  ![8, 0, 13, 8, 7, 8, 13, 8, 36, 8, 13, 8, 13, 28],
  ![7, 13, 0, 7, 7, 11, 13, 7, 7, 8, 13, 7, 7, 30],
  ![16, 8, 7, 0, 22, 26, 16, 16, 22, 8, 7, 16, 16, 22],
  ![7, 7, 7, 22, 0, 31, 21, 7, 7, 7, 7, 16, 21, 22],
  ![8, 8, 11, 26, 31, 0, 31, 9, 7, 8, 9, 16, 17, 26],
  ![8, 13, 13, 16, 21, 31, 0, 9, 7, 8, 13, 16, 21, 28],
  ![32, 8, 7, 16, 7, 9, 9, 0, 32, 32, 37, 32, 37, 32],
  ![32, 36, 7, 22, 7, 7, 7, 32, 0, 32, 36, 32, 36, 46],
  ![8, 8, 8, 8, 7, 8, 8, 32, 32, 0, 44, 32, 32, 44],
  ![8, 13, 13, 7, 7, 9, 13, 37, 36, 44, 0, 32, 37, 44],
  ![16, 8, 7, 16, 16, 16, 16, 32, 32, 32, 32, 0, 52, 52],
  ![16, 13, 7, 16, 21, 17, 21, 37, 36, 32, 37, 52, 0, 52],
  ![8, 28, 30, 22, 22, 26, 28, 32, 46, 44, 44, 52, 52, 0]]

theorem Ptrue : ∀ j : Fin 14, NN.testBit (P j) = true := by decide

theorem Plt : ∀ j : Fin 14, P j < 64 := by decide

theorem Wlt : ∀ j k : Fin 14, W j k < 64 := by decide

theorem Wfalse : ∀ j k : Fin 14, j ≠ k → NN.testBit (W j k) = false := by decide

theorem Wagree : ∀ j k : Fin 14, j ≠ k → ∀ i : Fin 6,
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
    14 ≤ cover.card := by
  have hex : ∀ j : Fin 14, ∃ cube ∈ cover, cov cube (dec (P j)) := by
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

end PEqualNP.Outside.L_lib_7122_aux

theorem PEqualNP.Outside.L_lib_7122 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_7122_aux.main cover hiff
  omega
