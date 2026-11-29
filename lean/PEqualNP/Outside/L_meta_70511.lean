import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70511_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [5, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70511_aux

theorem PEqualNP.Outside.L_meta_70511 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166113 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70511_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70511_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
