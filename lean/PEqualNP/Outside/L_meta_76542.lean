import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76542_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [26, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [28, 10]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_76542_aux

theorem PEqualNP.Outside.L_meta_76542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29836024673 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76542_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76542_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
