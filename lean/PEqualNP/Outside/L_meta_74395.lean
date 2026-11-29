import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74395_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74395_aux

theorem PEqualNP.Outside.L_meta_74395 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873699 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74395_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74395_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
