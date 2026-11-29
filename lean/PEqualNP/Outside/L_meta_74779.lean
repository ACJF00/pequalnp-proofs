import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74779_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [21, 8]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_74779_aux

theorem PEqualNP.Outside.L_meta_74779 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983881 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74779_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74779_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
