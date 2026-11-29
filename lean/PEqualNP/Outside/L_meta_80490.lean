import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80490_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80490_aux

theorem PEqualNP.Outside.L_meta_80490 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54583117949 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80490_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80490_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
