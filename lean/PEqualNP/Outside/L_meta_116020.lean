import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116020_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_116020_aux

theorem PEqualNP.Outside.L_meta_116020 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235619 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116020_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116020_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
