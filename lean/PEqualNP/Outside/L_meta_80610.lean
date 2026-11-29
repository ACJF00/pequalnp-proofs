import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80610_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80610_aux

theorem PEqualNP.Outside.L_meta_80610 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13667211733 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80610_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80610_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
