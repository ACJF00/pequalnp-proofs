import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80682_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [23, 6]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80682_aux

theorem PEqualNP.Outside.L_meta_80682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7677270100 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80682_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80682_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
