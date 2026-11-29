import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80806_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [4, 27]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80806_aux

theorem PEqualNP.Outside.L_meta_80806 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8182164151 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80806_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80806_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
