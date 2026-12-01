import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120202_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120202_aux

theorem PEqualNP.Outside.L_meta_120202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20417633 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120202_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120202_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
