import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74787_aux

def circ : Circuit :=
  ⟨[⟨.not, [8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74787_aux

theorem PEqualNP.Outside.L_meta_74787 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983905 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74787_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74787_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
