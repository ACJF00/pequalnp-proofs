import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76515_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [22, 2]⟩, ⟨.or, [23, 3]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76515_aux

theorem PEqualNP.Outside.L_meta_76515 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36638514300 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76515_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76515_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
