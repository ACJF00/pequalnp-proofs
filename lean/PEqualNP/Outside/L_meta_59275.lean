import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59275_aux

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [19]⟩, ⟨.or, [20, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_59275_aux

open PEqualNP.Outside.L_meta_59275_aux in
theorem PEqualNP.Outside.L_meta_59275 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376497 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
