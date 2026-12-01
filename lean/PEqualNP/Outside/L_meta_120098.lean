import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120098_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120098_aux

theorem PEqualNP.Outside.L_meta_120098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397633 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120098_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120098_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
