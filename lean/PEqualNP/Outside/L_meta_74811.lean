import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74811_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [6, 16]⟩, ⟨.not, [18]⟩, ⟨.and, [11, 17]⟩, ⟨.not, [19]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74811_aux

theorem PEqualNP.Outside.L_meta_74811 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988011 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74811_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74811_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
