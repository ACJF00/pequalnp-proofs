import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74309_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [10, 20]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [15, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_74309_aux

theorem PEqualNP.Outside.L_meta_74309 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317479 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74309_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74309_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
