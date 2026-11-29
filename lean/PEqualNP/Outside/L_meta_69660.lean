import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69660_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 9]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [23, 2]⟩, ⟨.or, [28, 3]⟩, ⟨.and, [29, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_69660_aux

theorem PEqualNP.Outside.L_meta_69660 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16334413610 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69660_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69660_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
