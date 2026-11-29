import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80216_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 10]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80216_aux

theorem PEqualNP.Outside.L_meta_80216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24063771726 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80216_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80216_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
