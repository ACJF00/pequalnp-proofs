import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75358_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75358_aux

theorem PEqualNP.Outside.L_meta_75358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75358_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75358_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
