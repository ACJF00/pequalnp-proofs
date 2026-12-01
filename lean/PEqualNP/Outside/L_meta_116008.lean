import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116008_aux

def circ : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116008_aux

theorem PEqualNP.Outside.L_meta_116008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231655 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116008_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116008_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
