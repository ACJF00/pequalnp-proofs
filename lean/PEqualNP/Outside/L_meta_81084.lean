import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81084_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [19, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 21]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_81084_aux

theorem PEqualNP.Outside.L_meta_81084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57715664160 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81084_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81084_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
