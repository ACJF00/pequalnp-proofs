import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116276_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_116276_aux

theorem PEqualNP.Outside.L_meta_116276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284455 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116276_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116276_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
