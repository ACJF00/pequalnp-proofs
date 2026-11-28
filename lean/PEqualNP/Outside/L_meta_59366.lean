import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59366_aux

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [13, 17]⟩, ⟨.not, [18]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [8, 20]⟩, ⟨.or, [0, 21]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [19, 24]⟩], 25⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_59366_aux

open PEqualNP.Outside.L_meta_59366_aux in
theorem PEqualNP.Outside.L_meta_59366 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 20 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682678 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
