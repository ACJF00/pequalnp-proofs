import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120076_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [5, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120076_aux

theorem PEqualNP.Outside.L_meta_120076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366945 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120076_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120076_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
