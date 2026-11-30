import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100291_aux
open PEqualNP.CircuitLowerBounds

def C0 : Circuit :=
  { gates := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.and, [3, 4]⟩], output := 5 }

def K0 : Finset (Fin C0.gates.length) := {⟨2, by decide⟩}
def P0 : Finset (Fin C0.gates.length) := {⟨0, by decide⟩, ⟨1, by decide⟩}

theorem C0val : ∀ x : Fin 3 → Bool,
    C0.eval (List.ofFn (Function.update x 2 false)) = (x 0 && x 1) := by
  decide

end PEqualNP.Outside.L_meta_100291_aux

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_100291_aux in
theorem PEqualNP.Outside.L_meta_100291 : ¬ (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  intro h
  have h' := h 3 C0 2 false K0 P0
  obtain ⟨D, -, hs, hD⟩ := h'
    (by intro g hg; simp [C0] at hg; rcases hg with rfl | rfl | rfl <;> simp)
    (by intro g hg; simp [C0] at hg; rcases hg with rfl | rfl | rfl <;> simp)
    ⟨fun _ => false, by decide⟩
    (by decide)
    (by decide)
    (by decide)
  have h0 : D.gates.length = 0 := by
    have h2 : P0.card = 2 := by decide
    have h1 : K0.card = 1 := by decide
    have h3 : C0.size = 3 := rfl
    rw [h1, h2, h3] at hs
    simp only [Circuit.size] at hs
    omega
  have hg : D.gates = [] := List.eq_nil_of_length_eq_zero h0
  have e : ∀ x : Fin 3 → Bool, (List.ofFn x).getD D.output false = (x 0 && x 1) := by
    intro x
    have := hD x
    rw [C0val] at this
    simp only [Circuit.eval, Circuit.wires, hg, List.foldl_nil] at this
    exact this
  have e1 := e ![true, true, false]
  have e2 := e ![true, false, false]
  have e3 := e ![false, true, false]
  rcases hO : D.output with _ | _ | o
  · rw [hO] at e2; simp at e2
  · rw [hO] at e3; simp at e3
  · rw [hO] at e1; simp at e1
