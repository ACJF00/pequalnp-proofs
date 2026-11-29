import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74363_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [14, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_74363_aux

theorem PEqualNP.Outside.L_meta_74363 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808033 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74363_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74363_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
