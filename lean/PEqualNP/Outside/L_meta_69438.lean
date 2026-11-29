import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69438_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_69438_aux

theorem PEqualNP.Outside.L_meta_69438 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60050693996 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69438_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69438_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
