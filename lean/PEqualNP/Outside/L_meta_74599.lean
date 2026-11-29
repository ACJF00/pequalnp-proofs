import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74599_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_74599_aux

theorem PEqualNP.Outside.L_meta_74599 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275111 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74599_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74599_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
