import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81012_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_81012_aux

theorem PEqualNP.Outside.L_meta_81012 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53659384614 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81012_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81012_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
