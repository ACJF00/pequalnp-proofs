import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80498_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [4, 20]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_80498_aux

theorem PEqualNP.Outside.L_meta_80498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9181231567 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80498_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80498_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
