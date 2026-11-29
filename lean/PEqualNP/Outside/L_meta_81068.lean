import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81068_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [19, 2]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [24, 4]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [29, 18]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_81068_aux

theorem PEqualNP.Outside.L_meta_81068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48132578826 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81068_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81068_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
