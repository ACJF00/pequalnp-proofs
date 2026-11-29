import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70484_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70484_aux

theorem PEqualNP.Outside.L_meta_70484 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096417 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70484_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70484_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
