import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74807_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [3, 17]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.not, [22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74807_aux

theorem PEqualNP.Outside.L_meta_74807 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985963 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74807_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74807_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
