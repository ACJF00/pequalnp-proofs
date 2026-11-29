import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70525_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_70525_aux

theorem PEqualNP.Outside.L_meta_70525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16224353 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70525_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70525_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
