import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74657_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74657_aux

theorem PEqualNP.Outside.L_meta_74657 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33533155 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74657_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74657_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
