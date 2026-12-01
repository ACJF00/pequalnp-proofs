import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116304_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116304_aux

theorem PEqualNP.Outside.L_meta_116304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17311015 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116304_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116304_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
