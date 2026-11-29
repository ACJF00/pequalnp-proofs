import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81066_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [23, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [26, 28]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_81066_aux

theorem PEqualNP.Outside.L_meta_81066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182475973 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81066_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81066_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
