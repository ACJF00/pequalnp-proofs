import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70549_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [9]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70549_aux

theorem PEqualNP.Outside.L_meta_70549 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229539 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70549_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70549_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
