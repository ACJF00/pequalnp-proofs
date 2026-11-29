import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80856_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80856_aux

theorem PEqualNP.Outside.L_meta_80856 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57954945114 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80856_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80856_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
