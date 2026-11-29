import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81062_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 10]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_81062_aux

theorem PEqualNP.Outside.L_meta_81062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62637378553 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81062_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81062_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
