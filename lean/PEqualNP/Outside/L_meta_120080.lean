import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120080_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [14, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_120080_aux

theorem PEqualNP.Outside.L_meta_120080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366959 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120080_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120080_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
