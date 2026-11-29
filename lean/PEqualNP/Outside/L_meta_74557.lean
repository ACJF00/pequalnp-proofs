import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74557_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74557_aux

theorem PEqualNP.Outside.L_meta_74557 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144295 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74557_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74557_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
