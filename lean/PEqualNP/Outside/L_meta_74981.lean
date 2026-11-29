import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74981_aux

def circ : Circuit :=
  ⟨[⟨.and, [5, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74981_aux

theorem PEqualNP.Outside.L_meta_74981 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672801 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74981_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74981_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
