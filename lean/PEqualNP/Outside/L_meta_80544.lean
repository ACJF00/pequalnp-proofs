import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80544_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80544_aux

theorem PEqualNP.Outside.L_meta_80544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54043616885 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80544_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80544_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
