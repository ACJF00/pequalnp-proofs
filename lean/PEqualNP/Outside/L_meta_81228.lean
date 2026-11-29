import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81228_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [27, 4]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_81228_aux

theorem PEqualNP.Outside.L_meta_81228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32131164144 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81228_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81228_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
