import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76485_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_76485_aux

theorem PEqualNP.Outside.L_meta_76485 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5760582255 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76485_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76485_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
