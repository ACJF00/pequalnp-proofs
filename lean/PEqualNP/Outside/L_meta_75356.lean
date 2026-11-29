import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75356_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75356_aux

theorem PEqualNP.Outside.L_meta_75356 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541615 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75356_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75356_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
