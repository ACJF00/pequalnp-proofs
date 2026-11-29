import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74317_aux

def circ : Circuit :=
  ⟨[⟨.and, [8, 9]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_74317_aux

theorem PEqualNP.Outside.L_meta_74317 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32539681 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74317_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74317_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
