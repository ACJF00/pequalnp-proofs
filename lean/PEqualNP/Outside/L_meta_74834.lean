import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74834_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [8, 17]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74834_aux

theorem PEqualNP.Outside.L_meta_74834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057639 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74834_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74834_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
