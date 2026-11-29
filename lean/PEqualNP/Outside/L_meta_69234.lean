import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69234_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 11]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 19]⟩, ⟨.or, [0, 21]⟩, ⟨.or, [10, 22]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [14, 24]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [20, 26]⟩, ⟨.or, [15, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_69234_aux

theorem PEqualNP.Outside.L_meta_69234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27006533612 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69234_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69234_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
