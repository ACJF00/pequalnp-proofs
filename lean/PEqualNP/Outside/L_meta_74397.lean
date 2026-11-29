import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74397_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [15, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74397_aux

theorem PEqualNP.Outside.L_meta_74397 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873701 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74397_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74397_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
