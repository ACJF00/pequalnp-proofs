import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80834_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [3, 25]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [28, 10]⟩, ⟨.or, [29, 11]⟩, ⟨.and, [5, 30]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [32, 22]⟩, ⟨.or, [33, 26]⟩, ⟨.or, [34, 27]⟩, ⟨.or, [35, 31]⟩], 36⟩

end PEqualNP.Outside.L_meta_80834_aux

theorem PEqualNP.Outside.L_meta_80834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63416507380 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80834_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80834_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
