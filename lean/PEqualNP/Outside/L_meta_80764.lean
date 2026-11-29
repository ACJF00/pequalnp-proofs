import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80764_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [3, 24]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 26]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80764_aux

theorem PEqualNP.Outside.L_meta_80764 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23116368923 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80764_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80764_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
