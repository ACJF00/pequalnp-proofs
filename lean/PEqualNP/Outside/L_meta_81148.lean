import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81148_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [26, 8]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_81148_aux

theorem PEqualNP.Outside.L_meta_81148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9339655543 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81148_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81148_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
