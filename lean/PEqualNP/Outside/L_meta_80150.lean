import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80150_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80150_aux

theorem PEqualNP.Outside.L_meta_80150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58553198548 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80150_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80150_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
