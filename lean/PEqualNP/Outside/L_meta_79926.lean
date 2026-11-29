import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_79926_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [23, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [25, 8]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_79926_aux

theorem PEqualNP.Outside.L_meta_79926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15003831337 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79926_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_79926_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
