import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116110_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116110_aux

theorem PEqualNP.Outside.L_meta_116110 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079329 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116110_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116110_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
