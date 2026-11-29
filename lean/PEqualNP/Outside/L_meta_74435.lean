import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74435_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74435_aux

theorem PEqualNP.Outside.L_meta_74435 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006823 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74435_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74435_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
