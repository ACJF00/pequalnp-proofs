import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74559_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74559_aux

theorem PEqualNP.Outside.L_meta_74559 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144301 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74559_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74559_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
