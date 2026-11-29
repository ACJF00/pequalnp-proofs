import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73791_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_73791_aux

theorem PEqualNP.Outside.L_meta_73791 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624617 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73791_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73791_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
