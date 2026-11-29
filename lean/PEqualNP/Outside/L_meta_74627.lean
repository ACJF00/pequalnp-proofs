import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74627_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [5, 20]⟩, ⟨.or, [4, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74627_aux

theorem PEqualNP.Outside.L_meta_74627 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33279471 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74627_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74627_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
