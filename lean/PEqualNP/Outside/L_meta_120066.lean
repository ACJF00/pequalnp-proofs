import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120066_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120066_aux

theorem PEqualNP.Outside.L_meta_120066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332738 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120066_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120066_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
