import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75323_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.not, [9]⟩, ⟨.not, [3]⟩, ⟨.not, [13]⟩, ⟨.not, [19]⟩], 23⟩

end PEqualNP.Outside.L_meta_75323_aux

theorem PEqualNP.Outside.L_meta_75323 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414639 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75323_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75323_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
