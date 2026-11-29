import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74377_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74377_aux

theorem PEqualNP.Outside.L_meta_74377 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810211 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74377_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74377_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
