import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75156_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75156_aux

theorem PEqualNP.Outside.L_meta_75156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33078503 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75156_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75156_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
