import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120028_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_120028_aux

theorem PEqualNP.Outside.L_meta_120028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18318369 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120028_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120028_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
