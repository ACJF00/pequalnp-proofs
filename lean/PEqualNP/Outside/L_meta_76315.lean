import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76315_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [24, 9]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_76315_aux

theorem PEqualNP.Outside.L_meta_76315 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64565883278 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76315_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76315_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
