import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74085_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74085_aux

theorem PEqualNP.Outside.L_meta_74085 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74085_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74085_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
