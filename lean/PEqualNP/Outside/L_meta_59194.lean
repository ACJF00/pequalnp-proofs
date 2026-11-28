import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59194_aux

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [15, 17]⟩, ⟨.not, [19]⟩, ⟨.or, [18, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59194_aux

open PEqualNP.Outside.L_meta_59194_aux in
theorem PEqualNP.Outside.L_meta_59194 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682804 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
