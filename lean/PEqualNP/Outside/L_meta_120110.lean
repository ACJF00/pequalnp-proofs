import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120110_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120110_aux

theorem PEqualNP.Outside.L_meta_120110 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398307 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120110_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120110_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
