import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81060_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [22, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [24, 9]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81060_aux

theorem PEqualNP.Outside.L_meta_81060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28661211220 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81060_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81060_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
