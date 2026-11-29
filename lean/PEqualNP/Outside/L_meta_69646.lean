import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69646_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [24, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69646_aux

theorem PEqualNP.Outside.L_meta_69646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28533512259 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69646_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69646_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
