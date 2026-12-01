import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120060_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120060_aux

theorem PEqualNP.Outside.L_meta_120060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332097 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120060_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120060_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
