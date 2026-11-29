import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80294_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80294_aux

theorem PEqualNP.Outside.L_meta_80294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5627595357 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80294_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80294_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
