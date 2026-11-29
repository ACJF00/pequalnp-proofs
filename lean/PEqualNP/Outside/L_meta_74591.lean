import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74591_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [4, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74591_aux

theorem PEqualNP.Outside.L_meta_74591 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33214063 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74591_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74591_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
