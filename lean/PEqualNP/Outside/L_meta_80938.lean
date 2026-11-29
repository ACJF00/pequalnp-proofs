import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80938_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80938_aux

theorem PEqualNP.Outside.L_meta_80938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31364665826 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80938_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80938_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
