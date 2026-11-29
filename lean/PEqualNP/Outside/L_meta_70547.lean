import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70547_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70547_aux

theorem PEqualNP.Outside.L_meta_70547 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228583 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70547_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70547_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
