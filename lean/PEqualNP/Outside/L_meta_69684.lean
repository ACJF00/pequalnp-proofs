import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69684_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [20, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69684_aux

theorem PEqualNP.Outside.L_meta_69684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36084465256 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69684_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69684_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
