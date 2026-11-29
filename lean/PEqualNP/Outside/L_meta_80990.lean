import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80990_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [19, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [26, 4]⟩, ⟨.or, [27, 5]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [30, 18]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80990_aux

theorem PEqualNP.Outside.L_meta_80990 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66131838526 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80990_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80990_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
