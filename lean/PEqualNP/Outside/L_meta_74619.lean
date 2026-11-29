import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74619_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74619_aux

theorem PEqualNP.Outside.L_meta_74619 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275371 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74619_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74619_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
