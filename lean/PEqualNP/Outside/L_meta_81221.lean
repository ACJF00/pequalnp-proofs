import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81221_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_81221_aux

theorem PEqualNP.Outside.L_meta_81221 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39836941511 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81221_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81221_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
