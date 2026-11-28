import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_59335_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [18, 22]⟩], 23⟩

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

end PEqualNP.Outside.L_meta_59335_aux

open PEqualNP.Outside.L_meta_59335_aux in
theorem PEqualNP.Outside.L_meta_59335 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584630 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
