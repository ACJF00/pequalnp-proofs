import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80108_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 26]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [28, 7]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80108_aux

theorem PEqualNP.Outside.L_meta_80108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80108_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80108_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
