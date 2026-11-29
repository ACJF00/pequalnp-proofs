import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70506_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70506_aux

theorem PEqualNP.Outside.L_meta_70506 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133348 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70506_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70506_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
