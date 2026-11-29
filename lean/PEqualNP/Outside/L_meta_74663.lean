import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74663_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [12, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_74663_aux

theorem PEqualNP.Outside.L_meta_74663 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537255 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74663_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74663_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
