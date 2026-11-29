import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74726_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [17]⟩, ⟨.not, [8]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74726_aux

theorem PEqualNP.Outside.L_meta_74726 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983521 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74726_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74726_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
