import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69700_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_69700_aux

theorem PEqualNP.Outside.L_meta_69700 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14123931407 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69700_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69700_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
