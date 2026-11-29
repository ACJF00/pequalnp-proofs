import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81201_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [18, 3]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_81201_aux

theorem PEqualNP.Outside.L_meta_81201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53347336644 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81201_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81201_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
