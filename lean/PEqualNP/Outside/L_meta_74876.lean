import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74876_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [13, 19]⟩, ⟨.not, [20]⟩, ⟨.or, [5, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74876_aux

theorem PEqualNP.Outside.L_meta_74876 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080737 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74876_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74876_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
