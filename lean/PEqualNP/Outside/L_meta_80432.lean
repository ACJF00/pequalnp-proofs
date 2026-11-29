import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80432_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 22]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80432_aux

theorem PEqualNP.Outside.L_meta_80432 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56014482141 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80432_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80432_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
