import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81032_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81032_aux

theorem PEqualNP.Outside.L_meta_81032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81032_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81032_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
