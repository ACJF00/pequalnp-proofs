import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74575_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74575_aux

theorem PEqualNP.Outside.L_meta_74575 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148463 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74575_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74575_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
