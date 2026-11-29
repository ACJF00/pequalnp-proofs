import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74499_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74499_aux

theorem PEqualNP.Outside.L_meta_74499 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080679 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74499_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74499_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
