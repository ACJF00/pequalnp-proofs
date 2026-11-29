import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74375_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74375_aux

theorem PEqualNP.Outside.L_meta_74375 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810209 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74375_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74375_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
