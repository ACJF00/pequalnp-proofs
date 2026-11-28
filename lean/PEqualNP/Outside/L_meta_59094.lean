import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59094_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [7, 16]⟩, ⟨.not, [15]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.not, [20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59094_aux

open PEqualNP.Outside.L_meta_59094_aux in
theorem PEqualNP.Outside.L_meta_59094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114738 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
