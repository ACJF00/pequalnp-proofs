import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75372_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 13]⟩], 15⟩

end PEqualNP.Outside.L_meta_75372_aux

theorem PEqualNP.Outside.L_meta_75372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553903 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75372_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75372_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
