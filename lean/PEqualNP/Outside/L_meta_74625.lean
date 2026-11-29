import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74625_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [17, 7]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_74625_aux

theorem PEqualNP.Outside.L_meta_74625 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33279469 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74625_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74625_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
