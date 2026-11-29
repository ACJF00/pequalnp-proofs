import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74605_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74605_aux

theorem PEqualNP.Outside.L_meta_74605 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275239 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74605_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74605_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
