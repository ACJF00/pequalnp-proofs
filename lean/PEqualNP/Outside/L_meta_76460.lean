import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76460_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [27, 11]⟩, ⟨.and, [26, 28]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_76460_aux

theorem PEqualNP.Outside.L_meta_76460 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49688857188 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76460_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76460_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
