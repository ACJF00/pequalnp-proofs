import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70518_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70518_aux

theorem PEqualNP.Outside.L_meta_70518 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16222241 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70518_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70518_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
