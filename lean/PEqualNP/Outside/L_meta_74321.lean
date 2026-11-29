import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74321_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [4, 13]⟩], 15⟩

end PEqualNP.Outside.L_meta_74321_aux

theorem PEqualNP.Outside.L_meta_74321 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32607265 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74321_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74321_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
