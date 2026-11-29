import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75277_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [11, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75277_aux

theorem PEqualNP.Outside.L_meta_75277 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275235 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75277_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75277_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
