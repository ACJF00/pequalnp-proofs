import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59203_aux

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [2, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [13, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_59203_aux

open PEqualNP.Outside.L_meta_59203_aux in
theorem PEqualNP.Outside.L_meta_59203 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
