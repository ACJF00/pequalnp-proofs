import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80426_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80426_aux

theorem PEqualNP.Outside.L_meta_80426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46342262184 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80426_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80426_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
