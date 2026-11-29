import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70311_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_70311_aux

theorem PEqualNP.Outside.L_meta_70311 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999297 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70311_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70311_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
