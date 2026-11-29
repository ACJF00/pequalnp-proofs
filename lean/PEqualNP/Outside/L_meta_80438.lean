import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80438_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [21, 3]⟩, ⟨.or, [26, 4]⟩, ⟨.or, [27, 5]⟩, ⟨.and, [28, 11]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80438_aux

theorem PEqualNP.Outside.L_meta_80438 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58784467586 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80438_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80438_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
