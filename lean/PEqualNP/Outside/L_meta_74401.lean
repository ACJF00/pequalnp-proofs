import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74401_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74401_aux

theorem PEqualNP.Outside.L_meta_74401 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875749 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74401_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74401_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
