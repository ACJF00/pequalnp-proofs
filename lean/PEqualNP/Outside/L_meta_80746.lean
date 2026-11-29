import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80746_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80746_aux

theorem PEqualNP.Outside.L_meta_80746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42270314508 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80746_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80746_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
