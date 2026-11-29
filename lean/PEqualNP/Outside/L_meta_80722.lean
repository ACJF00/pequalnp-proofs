import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80722_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 2]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 10]⟩, ⟨.or, [24, 3]⟩, ⟨.or, [28, 4]⟩, ⟨.and, [29, 11]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [31, 19]⟩, ⟨.or, [32, 22]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_80722_aux

theorem PEqualNP.Outside.L_meta_80722 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27828141488 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80722_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80722_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
