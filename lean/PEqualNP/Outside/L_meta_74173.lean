import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74173_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [6, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74173_aux

theorem PEqualNP.Outside.L_meta_74173 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988013 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74173_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74173_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
