import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116206_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_116206_aux

theorem PEqualNP.Outside.L_meta_116206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17147110 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116206_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116206_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
