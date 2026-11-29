import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74191_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74191_aux

theorem PEqualNP.Outside.L_meta_74191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057639 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74191_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74191_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
