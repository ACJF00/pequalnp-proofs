import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_135974_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [3, 24]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_135974_aux

theorem PEqualNP.Outside.L_meta_135974 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14004434669 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135974_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_135974_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
