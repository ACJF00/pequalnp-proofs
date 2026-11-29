import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69666_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [3, 23]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69666_aux

theorem PEqualNP.Outside.L_meta_69666 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3334235788 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69666_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69666_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
