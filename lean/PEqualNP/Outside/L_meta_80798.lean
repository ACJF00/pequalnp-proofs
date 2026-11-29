import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80798_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 19]⟩, ⟨.and, [17, 21]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [4, 23]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [22, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_80798_aux

theorem PEqualNP.Outside.L_meta_80798 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34147867968 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80798_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80798_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
