import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80642_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [26, 9]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80642_aux

theorem PEqualNP.Outside.L_meta_80642 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49144438242 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80642_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80642_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
