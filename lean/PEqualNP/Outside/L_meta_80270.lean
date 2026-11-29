import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80270_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [21, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80270_aux

theorem PEqualNP.Outside.L_meta_80270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40939040246 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80270_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80270_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
