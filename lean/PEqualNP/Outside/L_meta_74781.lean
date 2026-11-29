import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74781_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_74781_aux

theorem PEqualNP.Outside.L_meta_74781 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983882 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74781_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74781_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
