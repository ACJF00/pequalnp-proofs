import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75317_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [14, 19]⟩, ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75317_aux

theorem PEqualNP.Outside.L_meta_75317 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414627 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75317_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75317_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
