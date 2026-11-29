import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74593_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [5, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_74593_aux

theorem PEqualNP.Outside.L_meta_74593 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33274979 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74593_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74593_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
