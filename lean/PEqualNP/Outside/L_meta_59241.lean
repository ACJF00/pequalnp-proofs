import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59241_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [1]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [7, 18]⟩, ⟨.not, [17]⟩, ⟨.or, [19, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59241_aux

open PEqualNP.Outside.L_meta_59241_aux in
theorem PEqualNP.Outside.L_meta_59241 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104694 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
