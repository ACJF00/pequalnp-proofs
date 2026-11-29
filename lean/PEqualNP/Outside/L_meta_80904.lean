import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80904_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [2, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80904_aux

theorem PEqualNP.Outside.L_meta_80904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31408502543 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80904_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80904_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
