import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70505_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70505_aux

theorem PEqualNP.Outside.L_meta_70505 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133347 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70505_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70505_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
