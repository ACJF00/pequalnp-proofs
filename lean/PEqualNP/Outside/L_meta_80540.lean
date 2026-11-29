import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80540_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [24, 9]⟩, ⟨.or, [25, 10]⟩, ⟨.and, [0, 26]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80540_aux

theorem PEqualNP.Outside.L_meta_80540 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57835283995 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80540_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80540_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
