import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80556_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [24, 7]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80556_aux

theorem PEqualNP.Outside.L_meta_80556 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10650956364 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80556_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80556_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
