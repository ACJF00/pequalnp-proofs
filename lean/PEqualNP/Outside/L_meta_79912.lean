import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_79912_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [23, 9]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [3, 25]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_79912_aux

theorem PEqualNP.Outside.L_meta_79912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3770531413 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79912_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_79912_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
