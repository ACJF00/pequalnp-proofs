import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59156_aux

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [13]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [3, 18]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [15, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59156_aux

open PEqualNP.Outside.L_meta_59156_aux in
theorem PEqualNP.Outside.L_meta_59156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491317 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
