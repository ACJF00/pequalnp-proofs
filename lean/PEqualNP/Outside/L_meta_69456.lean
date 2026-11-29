import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69456_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [0, 22]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [26, 8]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69456_aux

theorem PEqualNP.Outside.L_meta_69456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6878070434 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69456_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69456_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
