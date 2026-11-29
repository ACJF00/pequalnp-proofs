import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80236_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [23, 9]⟩, ⟨.or, [24, 10]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [4, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80236_aux

theorem PEqualNP.Outside.L_meta_80236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47840017260 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80236_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80236_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
