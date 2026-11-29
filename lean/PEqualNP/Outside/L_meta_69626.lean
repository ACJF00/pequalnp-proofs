import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69626_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [19, 9]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [22, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_69626_aux

theorem PEqualNP.Outside.L_meta_69626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13788252852 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69626_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69626_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
