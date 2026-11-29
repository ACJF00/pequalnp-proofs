import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80886_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80886_aux

theorem PEqualNP.Outside.L_meta_80886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37037620324 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80886_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80886_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
