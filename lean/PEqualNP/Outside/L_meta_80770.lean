import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80770_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [28, 10]⟩, ⟨.and, [5, 29]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_80770_aux

theorem PEqualNP.Outside.L_meta_80770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23296881662 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80770_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80770_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
