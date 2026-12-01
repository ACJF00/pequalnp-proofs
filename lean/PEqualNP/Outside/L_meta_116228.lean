import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116228_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 8]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_116228_aux

theorem PEqualNP.Outside.L_meta_116228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17249639 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116228_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116228_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
