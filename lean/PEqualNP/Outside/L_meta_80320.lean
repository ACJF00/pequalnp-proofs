import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80320_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_80320_aux

theorem PEqualNP.Outside.L_meta_80320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38786441712 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80320_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80320_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
