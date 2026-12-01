import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116324_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116324_aux

theorem PEqualNP.Outside.L_meta_116324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17316929 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116324_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116324_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
