import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74583_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [22, 16]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_74583_aux

theorem PEqualNP.Outside.L_meta_74583 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213927 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74583_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74583_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
