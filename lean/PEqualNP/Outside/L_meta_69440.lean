import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69440_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69440_aux

theorem PEqualNP.Outside.L_meta_69440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18201213926 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69440_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69440_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
