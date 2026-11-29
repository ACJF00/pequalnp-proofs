import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69628_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_69628_aux

theorem PEqualNP.Outside.L_meta_69628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38586613812 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69628_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69628_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
