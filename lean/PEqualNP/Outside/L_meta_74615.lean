import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74615_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [5, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74615_aux

theorem PEqualNP.Outside.L_meta_74615 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275367 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74615_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74615_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
