import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70552_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [13]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70552_aux

theorem PEqualNP.Outside.L_meta_70552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229574 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70552_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70552_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
