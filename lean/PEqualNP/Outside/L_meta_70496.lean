import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70496_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70496_aux

theorem PEqualNP.Outside.L_meta_70496 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097508 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70496_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70496_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
