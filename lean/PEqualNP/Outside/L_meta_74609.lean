import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74609_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74609_aux

theorem PEqualNP.Outside.L_meta_74609 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275243 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74609_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74609_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
