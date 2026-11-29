import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74207_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [23, 16]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74207_aux

theorem PEqualNP.Outside.L_meta_74207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74207_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74207_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
