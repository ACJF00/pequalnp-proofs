import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116338_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116338_aux

theorem PEqualNP.Outside.L_meta_116338 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317095 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116338_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116338_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
