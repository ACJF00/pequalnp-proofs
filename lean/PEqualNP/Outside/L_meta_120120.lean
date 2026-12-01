import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120120_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_120120_aux

theorem PEqualNP.Outside.L_meta_120120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398689 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120120_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120120_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
