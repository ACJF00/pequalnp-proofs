import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120032_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_120032_aux

theorem PEqualNP.Outside.L_meta_120032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18320417 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120032_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120032_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
