import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116132_aux

def circ : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116132_aux

theorem PEqualNP.Outside.L_meta_116132 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079494 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116132_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116132_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
