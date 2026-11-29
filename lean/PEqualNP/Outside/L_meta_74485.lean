import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74485_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [16, 20]⟩, ⟨.and, [7, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74485_aux

theorem PEqualNP.Outside.L_meta_74485 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33076583 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74485_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74485_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
