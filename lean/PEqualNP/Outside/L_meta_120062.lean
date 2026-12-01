import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120062_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120062_aux

theorem PEqualNP.Outside.L_meta_120062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332110 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120062_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120062_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
