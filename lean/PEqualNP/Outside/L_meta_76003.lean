import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76003_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [26, 4]⟩, ⟨.or, [27, 5]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 21]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_76003_aux

theorem PEqualNP.Outside.L_meta_76003 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57794331038 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76003_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76003_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
