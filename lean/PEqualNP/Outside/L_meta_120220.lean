import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120220_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120220_aux

theorem PEqualNP.Outside.L_meta_120220 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20425959 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120220_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120220_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
