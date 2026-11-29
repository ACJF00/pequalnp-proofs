import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74265_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_74265_aux

theorem PEqualNP.Outside.L_meta_74265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74265_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74265_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
