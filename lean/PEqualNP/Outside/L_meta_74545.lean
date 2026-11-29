import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74545_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 18]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74545_aux

theorem PEqualNP.Outside.L_meta_74545 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144227 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74545_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74545_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
