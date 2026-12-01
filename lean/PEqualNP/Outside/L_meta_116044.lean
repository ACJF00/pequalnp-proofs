import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116044_aux

def circ : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_116044_aux

theorem PEqualNP.Outside.L_meta_116044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16236001 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116044_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116044_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
