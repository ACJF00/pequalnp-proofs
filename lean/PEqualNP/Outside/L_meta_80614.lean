import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80614_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80614_aux

theorem PEqualNP.Outside.L_meta_80614 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12843759730 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80614_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80614_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
