import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76328_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 7]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [24, 9]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76328_aux

theorem PEqualNP.Outside.L_meta_76328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11848289465 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76328_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76328_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
