import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75192_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [10, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [19, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_75192_aux

theorem PEqualNP.Outside.L_meta_75192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142119 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75192_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75192_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
