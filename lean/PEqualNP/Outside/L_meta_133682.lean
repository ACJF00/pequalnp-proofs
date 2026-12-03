import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133682_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133682_aux

theorem PEqualNP.Outside.L_meta_133682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497893 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133682_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133682_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
