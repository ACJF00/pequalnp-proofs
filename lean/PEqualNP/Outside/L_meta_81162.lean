import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81162_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 3]⟩, ⟨.and, [24, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [26, 10]⟩, ⟨.and, [0, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_81162_aux

theorem PEqualNP.Outside.L_meta_81162 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19118598741 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81162_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81162_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
