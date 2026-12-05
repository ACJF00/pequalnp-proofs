import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25386_aux

def third (x y : Fin 3) : Fin 3 := -(x + y)

def M' (p0 p1 q0 q1 : Fin 3) (a b : Bool) : Fin 3 :=
  cond a (if cond b q1 q0 = p0 then third p0 p1 else p0)
    (if cond b q1 q0 = p1 then third p0 p1 else p1)

theorem uniq : ∀ p0 p1 q v w : Fin 3, p0 ≠ p1 → v ≠ p0 → v ≠ q → w ≠ p1 → w ≠ q → v ≠ w →
    v = (if q = p1 then third p0 p1 else p1) ∧ w = (if q = p0 then third p0 p1 else p0) := by
  intro p0
  fin_cases p0 <;> decide

theorem key (u v : Bool → Fin 3) (mm : Bool → Bool → Fin 3) (hu : u false ≠ u true)
    (h1 : ∀ a b, mm a b ≠ u a ∧ mm a b ≠ v b) (h2 : ∀ b, mm false b ≠ mm true b) :
    ∀ a b, mm a b = M' (u false) (u true) (v false) (v true) a b := by
  intro a b
  have := uniq (u false) (u true) (v b) (mm false b) (mm true b) hu (h1 false b).1 (h1 false b).2
    (h1 true b).1 (h1 true b).2 (h2 b)
  cases a <;> cases b
  · exact this.1
  · exact this.1
  · exact this.2
  · exact this.2

theorem Mok : ∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → ∀ a b : Bool,
    M' p0 p1 q0 q1 a b ≠ cond a p1 p0 ∧ M' p0 p1 q0 q1 a b ≠ cond b q1 q0 ∧
    M' p0 p1 q0 q1 false b ≠ M' p0 p1 q0 q1 true b := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core : ∀ p0 p1 q0 q1 r0 r1 s0 s1 : Fin 3, ∀ c : Bool,
    p0 ≠ p1 → q0 ≠ q1 → r0 ≠ r1 → s0 ≠ s1 →
    ((∀ a b g d : Bool, xor (xor a b) (xor g d) = !c →
        M' p0 p1 q0 q1 a b ≠ M' r0 r1 s0 s1 g d) ↔
      ((∃ k : Fin 3, k ≠ p0 ∧ k ≠ p1 ∧ k ≠ q0 ∧ k ≠ q1 ∧ k ≠ r0 ∧ k ≠ r1 ∧ k ≠ s0 ∧ k ≠ s1) ∧
        ((p0 = q0 ↔ r0 = s0) ↔ c = false))) := by
  intro p0 p1 q0 q1 r0
  fin_cases p0 <;> fin_cases p1 <;> fin_cases q0 <;> fin_cases q1 <;> fin_cases r0 <;>
    decide +kernel

end PEqualNP.Outside.L_lib_25386_aux

open PEqualNP.Outside.L_lib_25386_aux in
theorem PEqualNP.Outside.L_lib_25386 : (∀ (c : Bool) (l : Fin 4 → Bool → Fin 3) (m n : Bool → Bool → Fin 3),
  (∀ i : Fin 4, l i false ≠ l i true) →
  (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
  (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
  (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d) →
  (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) ∧ (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false)) ∧ (∀ (c : Bool) (l : Fin 4 → Bool → Fin 3),
  (∀ i : Fin 4, l i false ≠ l i true) → (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) → (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) →
  ∃ m n : Bool → Bool → Fin 3,
  (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
  (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
  (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d)) ∧ (∀ (nb ne d : ℕ) (inc : ℕ → Fin d → ℕ) (x : ℕ → ZMod 2),
  (∀ v : ℕ, v < nb → ∀ i : Fin d, inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  ∑ v ∈ Finset.range nb, ∑ i : Fin d, x (inc v i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c l m n hl ⟨hmn1, hmn2, hmn3⟩
    have hm := key (l 0) (l 1) m (hl 0) (fun a b => ⟨(hmn1 a b).1, (hmn1 a b).2.1⟩)
      (fun b => (hmn2 b).1)
    have hn := key (l 2) (l 3) n (hl 2) (fun a b => ⟨(hmn1 a b).2.2.1, (hmn1 a b).2.2.2⟩)
      (fun b => (hmn2 b).2)
    have hc := (core (l 0 false) (l 0 true) (l 1 false) (l 1 true) (l 2 false) (l 2 true)
      (l 3 false) (l 3 true) c (hl 0) (hl 1) (hl 2) (hl 3)).1
      (fun a b g d h => by rw [← hm, ← hn]; exact hmn3 a b g d h)
    obtain ⟨⟨k, h1, h2, h3, h4, h5, h6, h7, h8⟩, hp⟩ := hc
    refine ⟨⟨k, ?_⟩, hp⟩
    intro i t
    match i, t with
    | 0, false => exact Ne.symm h1
    | 0, true => exact Ne.symm h2
    | 1, false => exact Ne.symm h3
    | 1, true => exact Ne.symm h4
    | 2, false => exact Ne.symm h5
    | 2, true => exact Ne.symm h6
    | 3, false => exact Ne.symm h7
    | 3, true => exact Ne.symm h8
  · intro c l hl ⟨k, hk⟩ hp
    refine ⟨fun a b => M' (l 0 false) (l 0 true) (l 1 false) (l 1 true) a b,
      fun a b => M' (l 2 false) (l 2 true) (l 3 false) (l 3 true) a b, ?_, ?_, ?_⟩
    · intro a b
      have e1 := Mok _ _ _ _ (hl 0) (hl 1) a b
      have e2 := Mok _ _ _ _ (hl 2) (hl 3) a b
      cases a <;> cases b
      · exact ⟨e1.1, e1.2.1, e2.1, e2.2.1⟩
      · exact ⟨e1.1, e1.2.1, e2.1, e2.2.1⟩
      · exact ⟨e1.1, e1.2.1, e2.1, e2.2.1⟩
      · exact ⟨e1.1, e1.2.1, e2.1, e2.2.1⟩
    · intro b
      exact ⟨(Mok _ _ _ _ (hl 0) (hl 1) false b).2.2, (Mok _ _ _ _ (hl 2) (hl 3) false b).2.2⟩
    · exact (core (l 0 false) (l 0 true) (l 1 false) (l 1 true) (l 2 false) (l 2 true)
        (l 3 false) (l 3 true) c (hl 0) (hl 1) (hl 2) (hl 3)).2
        ⟨⟨k, fun h => hk 0 false h.symm, fun h => hk 0 true h.symm, fun h => hk 1 false h.symm,
          fun h => hk 1 true h.symm, fun h => hk 2 false h.symm, fun h => hk 2 true h.symm,
          fun h => hk 3 false h.symm, fun h => hk 3 true h.symm⟩, hp⟩
  · intro nb ne d inc x hinc hcard
    rw [← Finset.sum_product (s := Finset.range nb) (t := (Finset.univ : Finset (Fin d)))
      (f := fun p => x (inc p.1 p.2))]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range nb ×ˢ (Finset.univ : Finset (Fin d)))
      (t := Finset.range ne) (g := fun p => inc p.1 p.2)]
    · apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.sum_congr rfl (g := fun _ => x j)]
      · rw [Finset.sum_const, hcard j (Finset.mem_range.mp hj)]
        rw [two_nsmul, ← two_mul]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      · intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    · intro p hp
      rw [Finset.mem_product] at hp
      exact Finset.mem_range.mpr (hinc p.1 (Finset.mem_range.mp hp.1) p.2)
