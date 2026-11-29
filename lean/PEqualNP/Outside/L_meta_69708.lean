import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69708_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [26, 10]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_69708_aux

theorem PEqualNP.Outside.L_meta_69708 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33643420208 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69708_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69708_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
