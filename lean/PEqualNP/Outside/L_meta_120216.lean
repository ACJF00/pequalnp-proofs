import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120216_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_120216_aux

theorem PEqualNP.Outside.L_meta_120216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423845 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120216_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120216_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
