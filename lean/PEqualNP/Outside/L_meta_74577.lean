import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74577_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74577_aux

theorem PEqualNP.Outside.L_meta_74577 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148527 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74577_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74577_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
