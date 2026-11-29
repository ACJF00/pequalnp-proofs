import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74349_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [6, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_74349_aux

theorem PEqualNP.Outside.L_meta_74349 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742499 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74349_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74349_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
