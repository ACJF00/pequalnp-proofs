import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80116_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [2, 21]⟩, ⟨.and, [18, 22]⟩, ⟨.or, [9, 23]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80116_aux

theorem PEqualNP.Outside.L_meta_80116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8794013610 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80116_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80116_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
