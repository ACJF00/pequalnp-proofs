import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70524_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70524_aux

theorem PEqualNP.Outside.L_meta_70524 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16224321 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70524_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70524_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
