import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76381_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [9, 19]⟩, ⟨.or, [6, 22]⟩, ⟨.or, [13, 20]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_76381_aux

theorem PEqualNP.Outside.L_meta_76381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55432627684 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76381_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76381_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
