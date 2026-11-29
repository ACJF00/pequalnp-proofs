import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74623_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74623_aux

theorem PEqualNP.Outside.L_meta_74623 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33279467 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74623_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74623_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
