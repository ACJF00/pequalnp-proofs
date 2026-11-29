import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74543_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [6, 18]⟩, ⟨.or, [4, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74543_aux

theorem PEqualNP.Outside.L_meta_74543 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144167 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74543_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74543_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
