import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81082_aux

def circ : Circuit :=
  ⟨[⟨.and, [5, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [1, 19]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [9, 22]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [20, 25]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [21, 27]⟩, ⟨.or, [26, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_81082_aux

theorem PEqualNP.Outside.L_meta_81082 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34319420836 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81082_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81082_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
