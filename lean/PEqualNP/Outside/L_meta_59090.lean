import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59090_aux

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [14, 17]⟩, ⟨.not, [16]⟩, ⟨.and, [18, 19]⟩], 20⟩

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

end PEqualNP.Outside.L_meta_59090_aux

open PEqualNP.Outside.L_meta_59090_aux in
theorem PEqualNP.Outside.L_meta_59090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279137982 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
