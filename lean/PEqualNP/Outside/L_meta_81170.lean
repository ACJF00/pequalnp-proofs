import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81170_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 22]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [25, 27]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [18, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_81170_aux

theorem PEqualNP.Outside.L_meta_81170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32588656028 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81170_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81170_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
