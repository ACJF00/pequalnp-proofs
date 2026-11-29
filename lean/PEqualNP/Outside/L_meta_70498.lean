import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70498_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70498_aux

theorem PEqualNP.Outside.L_meta_70498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70498_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70498_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
