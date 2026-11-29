import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75083_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_75083_aux

theorem PEqualNP.Outside.L_meta_75083 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004643 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75083_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75083_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
