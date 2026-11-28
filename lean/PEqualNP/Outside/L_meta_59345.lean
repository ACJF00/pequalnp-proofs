import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59345_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [13]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [2, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [16, 21]⟩, ⟨.and, [17, 22]⟩], 23⟩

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

end PEqualNP.Outside.L_meta_59345_aux

open PEqualNP.Outside.L_meta_59345_aux in
theorem PEqualNP.Outside.L_meta_59345 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683710 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
