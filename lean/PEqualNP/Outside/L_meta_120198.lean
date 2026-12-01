import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120198_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [12, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_120198_aux

theorem PEqualNP.Outside.L_meta_120198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362669 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120198_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120198_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
