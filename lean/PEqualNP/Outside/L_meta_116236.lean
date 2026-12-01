import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116236_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [15, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_116236_aux

theorem PEqualNP.Outside.L_meta_116236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17271907 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116236_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116236_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
