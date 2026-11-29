import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73587_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_73587_aux

theorem PEqualNP.Outside.L_meta_73587 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755681 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73587_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73587_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
