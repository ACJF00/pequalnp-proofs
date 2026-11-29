import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76063_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [2, 24]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_76063_aux

theorem PEqualNP.Outside.L_meta_76063 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 157270797 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76063_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76063_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
