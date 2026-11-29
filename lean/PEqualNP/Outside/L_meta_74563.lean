import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74563_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74563_aux

theorem PEqualNP.Outside.L_meta_74563 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33146415 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74563_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74563_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
