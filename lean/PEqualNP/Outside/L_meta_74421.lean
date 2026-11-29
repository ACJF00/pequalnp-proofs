import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74421_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [11, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_74421_aux

theorem PEqualNP.Outside.L_meta_74421 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004643 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74421_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74421_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
