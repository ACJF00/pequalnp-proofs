import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73843_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_73843_aux

theorem PEqualNP.Outside.L_meta_73843 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955235 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73843_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73843_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
