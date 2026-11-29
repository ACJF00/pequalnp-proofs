import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74479_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74479_aux

theorem PEqualNP.Outside.L_meta_74479 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074403 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74479_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74479_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
