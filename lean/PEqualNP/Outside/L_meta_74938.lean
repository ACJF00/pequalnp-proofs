import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74938_aux

def circ : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74938_aux

theorem PEqualNP.Outside.L_meta_74938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74938_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74938_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
