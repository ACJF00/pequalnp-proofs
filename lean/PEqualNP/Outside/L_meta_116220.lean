import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116220_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_116220_aux

theorem PEqualNP.Outside.L_meta_116220 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214689 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116220_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116220_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
