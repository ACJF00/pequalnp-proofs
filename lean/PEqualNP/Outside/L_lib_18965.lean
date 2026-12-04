import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18965_aux

theorem fin3 : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide

theorem key {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ u : Fin n, ¬adj u u)
    (u v w : Fin n) (i j k : Fin 3)
    (hx : (u = w ∧ i ≠ k) ∨ (adj u w ∧ i = k))
    (hy : (v = w ∧ j ≠ k) ∨ (adj v w ∧ j = k)) :
    (u = v ∧ w = u ∧ k ≠ i ∧ k ≠ j) ∨
    (i = j ∧ k = i ∧ adj u w ∧ adj v w) ∨
    (u ≠ v ∧ i ≠ j ∧ w = u ∧ k = j) ∨ (u ≠ v ∧ i ≠ j ∧ w = v ∧ k = i) := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · subst h1; subst h3
    exact Or.inl ⟨rfl, rfl, Ne.symm h2, Ne.symm h4⟩
  · subst h1; subst h4
    refine Or.inr (Or.inr (Or.inl ⟨?_, h2, rfl, rfl⟩))
    rintro rfl
    exact hirr _ h3
  · subst h3; subst h2
    refine Or.inr (Or.inr (Or.inr ⟨?_, Ne.symm h4, rfl, rfl⟩))
    rintro rfl
    exact hirr _ h1
  · subst h2; subst h4
    exact Or.inr (Or.inl ⟨rfl, rfl, h1, h3⟩)

end PEqualNP.Outside.L_lib_18965_aux

open PEqualNP.Outside.L_lib_18965_aux in
theorem PEqualNP.Outside.L_lib_18965 : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
  (∀ u : Fin n, ¬adj u u) →
  (∀ u v : Fin n, adj u v → adj v u) →
  (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬(adj a b ∧ adj b c ∧ adj c d ∧ adj d a)) →
  let rel : (Fin n × Fin 3) → (Fin n × Fin 3) → Prop :=
    fun x y => (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (adj x.1 y.1 ∧ x.2 = y.2);
  ∀ (x y : Fin n × Fin 3), x ≠ y →
    ((Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel x z ∧ rel y z)).card ≤ 2 := by
  intro n adj _ hirr hsym hc4 rel x y hxy
  obtain ⟨u, i⟩ := x
  obtain ⟨v, j⟩ := y
  by_contra hc
  rw [not_le, Finset.two_lt_card] at hc
  obtain ⟨⟨w1, k1⟩, h1, ⟨w2, k2⟩, h2, ⟨w3, k3⟩, h3, h12, h13, h23⟩ := hc
  rw [Finset.mem_filter] at h1 h2 h3
  have e1 := key adj hirr u v w1 i j k1 h1.2.1 h1.2.2
  have e2 := key adj hirr u v w2 i j k2 h2.2.1 h2.2.2
  have e3 := key adj hirr u v w3 i j k3 h3.2.1 h3.2.2
  by_cases huv : u = v
  · subst huv
    by_cases hij : i = j
    · subst hij; exact hxy rfl
    have f1 : w1 = u ∧ k1 ≠ i ∧ k1 ≠ j := by
      rcases e1 with ⟨_, a, b, c⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
      · exact ⟨a, b, c⟩
      · exact absurd a hij
      · exact absurd rfl a
      · exact absurd rfl a
    have f2 : w2 = u ∧ k2 ≠ i ∧ k2 ≠ j := by
      rcases e2 with ⟨_, a, b, c⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
      · exact ⟨a, b, c⟩
      · exact absurd a hij
      · exact absurd rfl a
      · exact absurd rfl a
    obtain ⟨rfl, a1, b1⟩ := f1
    obtain ⟨rfl, a2, b2⟩ := f2
    have := fin3 i j k1 k2 hij a1 b1 a2 b2
    subst this
    exact h12 rfl
  · by_cases hij : i = j
    · subst hij
      have f1 : k1 = i ∧ adj u w1 ∧ adj v w1 := by
        rcases e1 with ⟨a, _⟩ | ⟨_, a, b, c⟩ | ⟨_, a, _⟩ | ⟨_, a, _⟩
        · exact absurd a huv
        · exact ⟨a, b, c⟩
        · exact absurd rfl a
        · exact absurd rfl a
      have f2 : k2 = i ∧ adj u w2 ∧ adj v w2 := by
        rcases e2 with ⟨a, _⟩ | ⟨_, a, b, c⟩ | ⟨_, a, _⟩ | ⟨_, a, _⟩
        · exact absurd a huv
        · exact ⟨a, b, c⟩
        · exact absurd rfl a
        · exact absurd rfl a
      obtain ⟨rfl, a1, b1⟩ := f1
      obtain ⟨rfl, a2, b2⟩ := f2
      have hw : w1 ≠ w2 := by
        rintro rfl
        exact h12 rfl
      exact hc4 u w1 v w2 huv hw ⟨a1, hsym _ _ b1, b2, hsym _ _ a2⟩
    · have g : ∀ w k, ((u = v ∧ w = u ∧ k ≠ i ∧ k ≠ j) ∨
          (i = j ∧ k = i ∧ adj u w ∧ adj v w) ∨
          (u ≠ v ∧ i ≠ j ∧ w = u ∧ k = j) ∨ (u ≠ v ∧ i ≠ j ∧ w = v ∧ k = i)) →
          (w = u ∧ k = j) ∨ (w = v ∧ k = i) := by
        intro w k e
        rcases e with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, a, b⟩ | ⟨_, _, a, b⟩
        · exact absurd a huv
        · exact absurd a hij
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr ⟨a, b⟩
      rcases g _ _ e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases g _ _ e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases g _ _ e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact h12 rfl | exact h13 rfl | exact h23 rfl
