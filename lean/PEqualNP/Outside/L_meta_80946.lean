import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80946_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 18]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [20, 23]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [24, 26]⟩, ⟨.or, [4, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80946_aux

theorem PEqualNP.Outside.L_meta_80946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37566914202 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80946_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80946_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
