import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80440_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [4, 21]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80440_aux

theorem PEqualNP.Outside.L_meta_80440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14630389603 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80440_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80440_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
