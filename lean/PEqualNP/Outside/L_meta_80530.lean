import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80530_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 8]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [22, 25]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 29]⟩], 32⟩

end PEqualNP.Outside.L_meta_80530_aux

theorem PEqualNP.Outside.L_meta_80530 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25742527667 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80530_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80530_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
