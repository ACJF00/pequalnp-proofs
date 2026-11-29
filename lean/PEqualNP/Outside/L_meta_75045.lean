import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75045_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_75045_aux

theorem PEqualNP.Outside.L_meta_75045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873571 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75045_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75045_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
