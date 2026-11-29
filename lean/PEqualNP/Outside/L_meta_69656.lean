import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69656_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [27, 9]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_69656_aux

theorem PEqualNP.Outside.L_meta_69656 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10172470455 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69656_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69656_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
