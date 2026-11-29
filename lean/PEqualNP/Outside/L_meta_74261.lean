import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74261_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74261_aux

theorem PEqualNP.Outside.L_meta_74261 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081004 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74261_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74261_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
