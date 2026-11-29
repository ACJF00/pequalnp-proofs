import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74337_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74337_aux

theorem PEqualNP.Outside.L_meta_74337 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738401 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74337_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74337_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
