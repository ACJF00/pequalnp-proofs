import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80824_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80824_aux

theorem PEqualNP.Outside.L_meta_80824 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16476907581 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80824_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80824_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
