import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74351_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [16, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_74351_aux

theorem PEqualNP.Outside.L_meta_74351 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74351_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74351_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
