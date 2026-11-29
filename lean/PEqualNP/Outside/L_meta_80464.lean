import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80464_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 8]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [24, 10]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80464_aux

theorem PEqualNP.Outside.L_meta_80464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20926069333 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80464_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80464_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
