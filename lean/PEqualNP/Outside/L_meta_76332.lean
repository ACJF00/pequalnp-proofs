import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76332_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [22, 8]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 21]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_76332_aux

theorem PEqualNP.Outside.L_meta_76332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42339586837 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76332_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76332_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
