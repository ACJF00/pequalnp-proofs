import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116034_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_116034_aux

theorem PEqualNP.Outside.L_meta_116034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235783 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116034_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116034_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
