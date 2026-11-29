import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69694_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69694_aux

theorem PEqualNP.Outside.L_meta_69694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11653274628 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69694_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69694_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
