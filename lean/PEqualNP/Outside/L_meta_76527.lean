import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76527_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_76527_aux

theorem PEqualNP.Outside.L_meta_76527 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76527_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76527_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
