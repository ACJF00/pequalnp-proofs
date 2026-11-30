import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98490_aux
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [⟨GateOp.and, [4, 1]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [6, 8]⟩,
      ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [11, 6]⟩,
      ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.or, [10, 13]⟩], output := 14 }

def L : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 10]

def F : List Bool → Bool := fun l => (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false)

theorem evalB : ∀ a b c d e f g : Bool,
    C.eval [a, b, c, d, e, f, g] = F [a, b, c, d, e, f, g] := by decide

theorem wireB : ∀ a b c d e f g : Bool,
    (C.wires [a, b, c, d, e, f, g]).getD 10 false = F ([a, b, c, d, e, f, g].set 0 false) := by
  decide

theorem coneL : ∀ w, w ∈ L → (w < 7 → w ≠ 0) ∧
    (7 ≤ w → ∀ g ∈ C.gates[w - 7]?, ∀ i ∈ g.inputs, i < w → i ∈ L) := by decide

theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ofFn7 (x : Fin 7 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  simp [List.ofFn_succ]

end PEqualNP.Outside.L_meta_98490_aux

open PEqualNP.Outside.L_meta_98490_aux in
theorem PEqualNP.Outside.L_meta_98490 : let F : List Bool → Bool := fun l => (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 7 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 7 → w ≠ 0) ∧ (7 ≤ w → ∀ g ∈ C.gates[w - 7]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 7 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) := by
  intro F'
  refine ⟨C, 10, mono, by decide, ?_, by decide, ⟨{w | w ∈ L}, by decide, coneL⟩, ?_⟩
  · intro x; rw [ofFn7]; exact evalB _ _ _ _ _ _ _
  · intro x; rw [ofFn7]; exact wireB _ _ _ _ _ _ _
