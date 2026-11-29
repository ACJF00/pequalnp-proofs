import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76353_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [1, 24]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_76353_aux

theorem PEqualNP.Outside.L_meta_76353 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61767402718 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76353_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76353_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
