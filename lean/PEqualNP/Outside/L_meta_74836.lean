import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74836_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [10, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [16, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_74836_aux

theorem PEqualNP.Outside.L_meta_74836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74836_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74836_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
