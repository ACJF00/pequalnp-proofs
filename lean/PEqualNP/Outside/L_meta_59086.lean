import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59086_aux

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.not, [10]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [18, 19]⟩], 20⟩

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

end PEqualNP.Outside.L_meta_59086_aux

open PEqualNP.Outside.L_meta_59086_aux in
theorem PEqualNP.Outside.L_meta_59086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104958 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
