import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74533_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74533_aux

theorem PEqualNP.Outside.L_meta_74533 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74533_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74533_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
