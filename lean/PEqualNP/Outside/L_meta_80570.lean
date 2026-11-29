import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80570_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [23, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80570_aux

theorem PEqualNP.Outside.L_meta_80570 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4996053884 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80570_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80570_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
