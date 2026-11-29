import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69664_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [20, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69664_aux

theorem PEqualNP.Outside.L_meta_69664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44666429796 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69664_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69664_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
