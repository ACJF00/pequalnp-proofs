import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116140_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_116140_aux

theorem PEqualNP.Outside.L_meta_116140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079526 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116140_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116140_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
