import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74639_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [13, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74639_aux

theorem PEqualNP.Outside.L_meta_74639 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414627 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74639_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74639_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
