import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81048_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [0, 22]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [17, 26]⟩, ⟨.and, [25, 28]⟩, ⟨.or, [27, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_81048_aux

theorem PEqualNP.Outside.L_meta_81048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33847611411 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81048_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81048_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
