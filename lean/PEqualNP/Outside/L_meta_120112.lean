import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120112_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120112_aux

theorem PEqualNP.Outside.L_meta_120112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398371 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120112_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120112_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
