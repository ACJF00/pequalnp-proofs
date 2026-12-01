import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116192_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_116192_aux

theorem PEqualNP.Outside.L_meta_116192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145029 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116192_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116192_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
