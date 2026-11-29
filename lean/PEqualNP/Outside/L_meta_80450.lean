import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80450_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80450_aux

theorem PEqualNP.Outside.L_meta_80450 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66679145701 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80450_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80450_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
