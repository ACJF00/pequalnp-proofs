import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116144_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116144_aux

theorem PEqualNP.Outside.L_meta_116144 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17080583 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116144_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116144_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
