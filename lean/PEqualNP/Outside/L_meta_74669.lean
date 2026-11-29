import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74669_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [3, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74669_aux

theorem PEqualNP.Outside.L_meta_74669 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537511 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74669_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74669_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
