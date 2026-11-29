import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75168_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75168_aux

theorem PEqualNP.Outside.L_meta_75168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080803 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75168_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75168_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
