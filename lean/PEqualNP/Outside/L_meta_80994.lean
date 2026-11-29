import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80994_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [3, 24]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [26, 7]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80994_aux

theorem PEqualNP.Outside.L_meta_80994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54381734614 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80994_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80994_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
