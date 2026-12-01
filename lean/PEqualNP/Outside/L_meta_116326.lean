import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116326_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_116326_aux

theorem PEqualNP.Outside.L_meta_116326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17316961 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116326_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116326_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
