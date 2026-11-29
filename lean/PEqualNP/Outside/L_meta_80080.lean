import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80080_aux

def circ : Circuit :=
  ⟨[⟨.or, [9, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [11, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [13, 24]⟩, ⟨.or, [3, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80080_aux

theorem PEqualNP.Outside.L_meta_80080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24041607478 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80080_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80080_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
