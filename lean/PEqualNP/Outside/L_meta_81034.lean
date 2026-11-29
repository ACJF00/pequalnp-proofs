import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81034_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_81034_aux

theorem PEqualNP.Outside.L_meta_81034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21254115137 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81034_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81034_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
