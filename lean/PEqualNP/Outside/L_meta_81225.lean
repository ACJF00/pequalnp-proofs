import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81225_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [26, 10]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_81225_aux

theorem PEqualNP.Outside.L_meta_81225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20793989473 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81225_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81225_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
