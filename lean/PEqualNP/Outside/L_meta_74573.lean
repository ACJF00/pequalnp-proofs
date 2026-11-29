import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74573_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74573_aux

theorem PEqualNP.Outside.L_meta_74573 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148399 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74573_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74573_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
