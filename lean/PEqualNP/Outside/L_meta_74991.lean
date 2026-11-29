import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74991_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [3]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_74991_aux

theorem PEqualNP.Outside.L_meta_74991 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738337 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74991_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74991_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
