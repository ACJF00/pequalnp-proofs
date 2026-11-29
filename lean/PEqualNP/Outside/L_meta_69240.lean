import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69240_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [25, 7]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_69240_aux

theorem PEqualNP.Outside.L_meta_69240 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66243064642 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69240_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69240_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
