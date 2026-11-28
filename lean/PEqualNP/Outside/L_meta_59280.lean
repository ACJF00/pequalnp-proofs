import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59280_aux

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [20, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_59280_aux

open PEqualNP.Outside.L_meta_59280_aux in
theorem PEqualNP.Outside.L_meta_59280 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551230 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
