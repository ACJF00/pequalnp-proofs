import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71034_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_71034_aux

theorem PEqualNP.Outside.L_meta_71034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52986840337 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71034_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71034_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
