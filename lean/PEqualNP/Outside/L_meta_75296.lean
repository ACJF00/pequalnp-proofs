import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75296_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [0, 17]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [14, 18]⟩, ⟨.not, [21]⟩], 22⟩

end PEqualNP.Outside.L_meta_75296_aux

theorem PEqualNP.Outside.L_meta_75296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275371 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75296_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75296_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
