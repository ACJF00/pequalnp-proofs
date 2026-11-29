import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81207_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 20]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81207_aux

theorem PEqualNP.Outside.L_meta_81207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17680966037 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81207_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81207_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
