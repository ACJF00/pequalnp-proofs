import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80884_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_80884_aux

theorem PEqualNP.Outside.L_meta_80884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37264558410 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80884_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80884_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
