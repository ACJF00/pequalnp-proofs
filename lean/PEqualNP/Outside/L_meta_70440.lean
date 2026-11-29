import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70440_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_70440_aux

theorem PEqualNP.Outside.L_meta_70440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030851 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70440_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70440_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
