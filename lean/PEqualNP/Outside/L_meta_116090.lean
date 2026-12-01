import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116090_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [4]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [13, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_116090_aux

theorem PEqualNP.Outside.L_meta_116090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17077345 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116090_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116090_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
