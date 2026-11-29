import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74121_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74121_aux

theorem PEqualNP.Outside.L_meta_74121 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983779 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74121_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74121_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
