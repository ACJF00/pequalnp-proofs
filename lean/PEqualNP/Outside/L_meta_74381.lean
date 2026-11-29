import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74381_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74381_aux

theorem PEqualNP.Outside.L_meta_74381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810279 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74381_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74381_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
