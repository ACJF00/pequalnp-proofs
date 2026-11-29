import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74503_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74503_aux

theorem PEqualNP.Outside.L_meta_74503 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080807 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74503_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74503_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
