import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120082_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120082_aux

theorem PEqualNP.Outside.L_meta_120082 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366991 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120082_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120082_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
