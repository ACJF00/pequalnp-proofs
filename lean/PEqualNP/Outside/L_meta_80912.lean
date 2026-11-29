import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80912_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_80912_aux

theorem PEqualNP.Outside.L_meta_80912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60212969873 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80912_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80912_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
