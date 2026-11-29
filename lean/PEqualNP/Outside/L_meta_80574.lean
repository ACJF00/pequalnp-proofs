import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80574_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [24, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [3, 26]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80574_aux

theorem PEqualNP.Outside.L_meta_80574 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62908374902 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80574_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80574_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
