import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80274_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [2, 21]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80274_aux

theorem PEqualNP.Outside.L_meta_80274 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25300508367 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80274_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80274_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
