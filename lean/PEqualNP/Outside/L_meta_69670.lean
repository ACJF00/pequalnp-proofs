import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69670_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 25]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_69670_aux

theorem PEqualNP.Outside.L_meta_69670 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57337145094 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69670_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69670_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
