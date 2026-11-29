import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75007_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [4, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75007_aux

theorem PEqualNP.Outside.L_meta_75007 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75007_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75007_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
