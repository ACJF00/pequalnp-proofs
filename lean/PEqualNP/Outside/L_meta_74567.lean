import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74567_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74567_aux

theorem PEqualNP.Outside.L_meta_74567 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148387 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74567_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74567_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
