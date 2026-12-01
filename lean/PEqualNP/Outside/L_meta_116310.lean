import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116310_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116310_aux

theorem PEqualNP.Outside.L_meta_116310 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312995 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116310_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116310_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
