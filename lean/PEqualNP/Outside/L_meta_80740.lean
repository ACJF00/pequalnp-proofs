import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80740_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [3, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80740_aux

theorem PEqualNP.Outside.L_meta_80740 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30880291941 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80740_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80740_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
