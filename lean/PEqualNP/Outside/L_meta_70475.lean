import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70475_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [10]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70475_aux

theorem PEqualNP.Outside.L_meta_70475 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096289 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70475_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70475_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
