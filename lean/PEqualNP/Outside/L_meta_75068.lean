import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75068_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [18]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_75068_aux

theorem PEqualNP.Outside.L_meta_75068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943329 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75068_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75068_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
