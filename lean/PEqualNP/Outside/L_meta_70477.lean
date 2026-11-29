import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70477_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70477_aux

theorem PEqualNP.Outside.L_meta_70477 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096352 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70477_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70477_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
