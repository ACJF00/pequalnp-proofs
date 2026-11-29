import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74525_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [11, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74525_aux

theorem PEqualNP.Outside.L_meta_74525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142179 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74525_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74525_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
