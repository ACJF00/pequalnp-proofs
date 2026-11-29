import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74307_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [20, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74307_aux

theorem PEqualNP.Outside.L_meta_74307 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74307_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74307_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
