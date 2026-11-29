import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80434_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 9]⟩, ⟨.and, [3, 24]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80434_aux

theorem PEqualNP.Outside.L_meta_80434 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46526342061 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80434_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80434_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
