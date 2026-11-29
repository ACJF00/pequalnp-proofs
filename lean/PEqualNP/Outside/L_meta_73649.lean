import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73649_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [22, 16]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_73649_aux

theorem PEqualNP.Outside.L_meta_73649 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841133 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73649_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73649_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
