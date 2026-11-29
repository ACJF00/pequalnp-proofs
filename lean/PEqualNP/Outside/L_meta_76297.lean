import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76297_aux

def circ : Circuit :=
  ⟨[⟨.and, [5, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [28, 17]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76297_aux

theorem PEqualNP.Outside.L_meta_76297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62018269076 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76297_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76297_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
