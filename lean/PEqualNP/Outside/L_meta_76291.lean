import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76291_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 2]⟩, ⟨.or, [21, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 10]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_76291_aux

theorem PEqualNP.Outside.L_meta_76291 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18487095099 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76291_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76291_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
