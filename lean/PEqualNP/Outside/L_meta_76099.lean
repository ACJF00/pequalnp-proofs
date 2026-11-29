import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76099_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76099_aux

theorem PEqualNP.Outside.L_meta_76099 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22517242965 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76099_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76099_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
