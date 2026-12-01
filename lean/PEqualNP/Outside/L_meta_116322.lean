import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116322_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_116322_aux

theorem PEqualNP.Outside.L_meta_116322 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17316897 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116322_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116322_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
