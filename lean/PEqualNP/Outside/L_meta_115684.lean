import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_115684_aux

def circ : Circuit :=
  ⟨[⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_115684_aux

theorem PEqualNP.Outside.L_meta_115684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_115684_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_115684_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
