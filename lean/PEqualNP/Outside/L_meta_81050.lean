import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81050_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81050_aux

theorem PEqualNP.Outside.L_meta_81050 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57534086405 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81050_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81050_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
