import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74165_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74165_aux

theorem PEqualNP.Outside.L_meta_74165 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985961 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74165_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74165_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
