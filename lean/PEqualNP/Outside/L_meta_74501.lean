import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74501_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74501_aux

theorem PEqualNP.Outside.L_meta_74501 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080803 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74501_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74501_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
