import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81191_aux

def circ : Circuit :=
  ⟨[⟨.or, [9, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [2, 21]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [24, 10]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81191_aux

theorem PEqualNP.Outside.L_meta_81191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24793406712 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81191_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81191_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
