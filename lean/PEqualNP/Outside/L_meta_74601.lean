import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74601_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74601_aux

theorem PEqualNP.Outside.L_meta_74601 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275235 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74601_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74601_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
