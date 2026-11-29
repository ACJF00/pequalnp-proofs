import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81056_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [21, 23]⟩, ⟨.and, [20, 24]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [1, 27]⟩, ⟨.and, [25, 28]⟩, ⟨.or, [26, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_81056_aux

theorem PEqualNP.Outside.L_meta_81056 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48020036462 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81056_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81056_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
