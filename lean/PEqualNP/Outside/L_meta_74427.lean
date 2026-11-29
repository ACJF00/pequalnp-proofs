import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74427_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [11, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74427_aux

theorem PEqualNP.Outside.L_meta_74427 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004771 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74427_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74427_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
