import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74521_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [8, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [17, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74521_aux

theorem PEqualNP.Outside.L_meta_74521 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142055 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74521_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74521_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
