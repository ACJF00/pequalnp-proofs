import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75170_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75170_aux

theorem PEqualNP.Outside.L_meta_75170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080807 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75170_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75170_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
