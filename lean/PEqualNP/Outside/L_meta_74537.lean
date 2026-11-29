import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74537_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [21, 16]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_74537_aux

theorem PEqualNP.Outside.L_meta_74537 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74537_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74537_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
