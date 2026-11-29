import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80604_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80604_aux

theorem PEqualNP.Outside.L_meta_80604 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67198240789 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80604_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80604_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
