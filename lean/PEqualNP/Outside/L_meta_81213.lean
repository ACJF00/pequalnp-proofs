import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81213_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81213_aux

theorem PEqualNP.Outside.L_meta_81213 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29148018687 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81213_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81213_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
