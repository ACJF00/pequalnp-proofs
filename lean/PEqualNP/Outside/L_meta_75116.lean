import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75116_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [13, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75116_aux

theorem PEqualNP.Outside.L_meta_75116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012961 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75116_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75116_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
