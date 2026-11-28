import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59286_aux

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [8, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.not, [20]⟩, ⟨.or, [19, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_59286_aux

open PEqualNP.Outside.L_meta_59286_aux in
theorem PEqualNP.Outside.L_meta_59286 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585146 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
