import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59117_aux

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [18, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59117_aux

open PEqualNP.Outside.L_meta_59117_aux in
theorem PEqualNP.Outside.L_meta_59117 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181562 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
