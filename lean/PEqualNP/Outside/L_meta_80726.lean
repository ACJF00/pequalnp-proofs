import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80726_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80726_aux

theorem PEqualNP.Outside.L_meta_80726 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57616494347 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80726_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80726_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
