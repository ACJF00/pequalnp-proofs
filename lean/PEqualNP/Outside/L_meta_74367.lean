import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74367_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74367_aux

theorem PEqualNP.Outside.L_meta_74367 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74367_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74367_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
