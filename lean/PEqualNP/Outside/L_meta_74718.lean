import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74718_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_74718_aux

theorem PEqualNP.Outside.L_meta_74718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958319 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74718_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74718_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
