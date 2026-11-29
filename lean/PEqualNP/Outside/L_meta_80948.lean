import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80948_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80948_aux

theorem PEqualNP.Outside.L_meta_80948 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20409450883 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80948_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80948_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
