import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80234_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80234_aux

theorem PEqualNP.Outside.L_meta_80234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26941633646 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80234_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80234_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
