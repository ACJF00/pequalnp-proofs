import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80502_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 8]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80502_aux

theorem PEqualNP.Outside.L_meta_80502 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42684525450 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80502_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80502_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
