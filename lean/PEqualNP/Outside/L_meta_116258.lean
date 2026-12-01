import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116258_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_116258_aux

theorem PEqualNP.Outside.L_meta_116258 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278183 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116258_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116258_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
