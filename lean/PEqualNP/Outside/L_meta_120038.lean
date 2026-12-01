import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120038_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120038_aux

theorem PEqualNP.Outside.L_meta_120038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18322529 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120038_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120038_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
