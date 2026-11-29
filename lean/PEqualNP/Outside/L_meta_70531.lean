import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70531_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70531_aux

theorem PEqualNP.Outside.L_meta_70531 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16226467 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70531_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70531_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
