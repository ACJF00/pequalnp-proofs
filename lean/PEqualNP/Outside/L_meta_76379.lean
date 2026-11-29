import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76379_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [23, 24]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [25, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_76379_aux

theorem PEqualNP.Outside.L_meta_76379 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1162322361 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76379_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76379_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
