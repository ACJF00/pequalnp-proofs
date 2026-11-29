import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74830_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [5]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.not, [18]⟩], 20⟩

end PEqualNP.Outside.L_meta_74830_aux

theorem PEqualNP.Outside.L_meta_74830 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74830_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74830_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
