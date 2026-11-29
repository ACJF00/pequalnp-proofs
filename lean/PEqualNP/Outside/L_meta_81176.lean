import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81176_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 8]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81176_aux

theorem PEqualNP.Outside.L_meta_81176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81176_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81176_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
