import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81172_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_81172_aux

theorem PEqualNP.Outside.L_meta_81172 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56443698356 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81172_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81172_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
