import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_135845_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [25, 6]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_135845_aux

theorem PEqualNP.Outside.L_meta_135845 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12398057740 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135845_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_135845_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
