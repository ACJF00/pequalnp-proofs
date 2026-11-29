import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80338_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80338_aux

theorem PEqualNP.Outside.L_meta_80338 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33166240464 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80338_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80338_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
