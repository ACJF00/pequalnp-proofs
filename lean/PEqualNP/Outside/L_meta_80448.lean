import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80448_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [23, 9]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80448_aux

theorem PEqualNP.Outside.L_meta_80448 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50319097089 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80448_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80448_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
