import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59333_aux

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [14, 18]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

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

end PEqualNP.Outside.L_meta_59333_aux

open PEqualNP.Outside.L_meta_59333_aux in
theorem PEqualNP.Outside.L_meta_59333 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270552894 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
