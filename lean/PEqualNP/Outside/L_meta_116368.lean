import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116368_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116368_aux

theorem PEqualNP.Outside.L_meta_116368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318415 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116368_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116368_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
