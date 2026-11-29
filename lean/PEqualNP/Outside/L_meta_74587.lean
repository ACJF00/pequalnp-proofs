import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74587_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74587_aux

theorem PEqualNP.Outside.L_meta_74587 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213935 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74587_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74587_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
