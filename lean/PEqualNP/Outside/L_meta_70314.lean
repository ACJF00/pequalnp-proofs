import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70314_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [18, 8]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [21, 17]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_70314_aux

theorem PEqualNP.Outside.L_meta_70314 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999302 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70314_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70314_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
