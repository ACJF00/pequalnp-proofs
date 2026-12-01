import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120074_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.not, [5]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120074_aux

theorem PEqualNP.Outside.L_meta_120074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333167 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120074_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120074_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
