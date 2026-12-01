import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120192_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_120192_aux

theorem PEqualNP.Outside.L_meta_120192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362657 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120192_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120192_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
