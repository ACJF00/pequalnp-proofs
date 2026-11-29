import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69698_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [23, 9]⟩, ⟨.or, [27, 10]⟩, ⟨.or, [28, 11]⟩, ⟨.and, [5, 29]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [31, 21]⟩, ⟨.or, [32, 22]⟩, ⟨.or, [33, 26]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_69698_aux

theorem PEqualNP.Outside.L_meta_69698 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64209210778 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69698_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69698_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
