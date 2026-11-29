import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81028_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 17]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [14, 21]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_81028_aux

theorem PEqualNP.Outside.L_meta_81028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28590776403 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81028_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81028_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
