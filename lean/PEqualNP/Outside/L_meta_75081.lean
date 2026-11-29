import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75081_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [19, 14]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_75081_aux

theorem PEqualNP.Outside.L_meta_75081 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004641 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75081_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75081_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
