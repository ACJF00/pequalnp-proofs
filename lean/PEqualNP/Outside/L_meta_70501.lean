import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70501_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.not, [18]⟩, ⟨.not, [13]⟩, ⟨.and, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70501_aux

theorem PEqualNP.Outside.L_meta_70501 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098535 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70501_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70501_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
