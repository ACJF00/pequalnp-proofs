import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74519_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [13, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74519_aux

theorem PEqualNP.Outside.L_meta_74519 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141991 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74519_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74519_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
