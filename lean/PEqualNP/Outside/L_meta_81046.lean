import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81046_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [24, 6]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81046_aux

theorem PEqualNP.Outside.L_meta_81046 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81046_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81046_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
