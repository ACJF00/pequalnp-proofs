import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70548_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70548_aux

theorem PEqualNP.Outside.L_meta_70548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228615 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70548_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70548_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
