import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74581_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74581_aux

theorem PEqualNP.Outside.L_meta_74581 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213923 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74581_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74581_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
