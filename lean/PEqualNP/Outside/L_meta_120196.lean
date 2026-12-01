import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120196_aux

def circ : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120196_aux

theorem PEqualNP.Outside.L_meta_120196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362660 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120196_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120196_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
