import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80206_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [21, 17]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 20]⟩], 25⟩

end PEqualNP.Outside.L_meta_80206_aux

theorem PEqualNP.Outside.L_meta_80206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4538360193 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80206_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80206_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
