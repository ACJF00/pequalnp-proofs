import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81197_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_81197_aux

theorem PEqualNP.Outside.L_meta_81197 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7993665708 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81197_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81197_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
