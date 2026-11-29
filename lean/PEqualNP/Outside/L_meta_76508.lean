import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76508_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [23, 9]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [26, 10]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_76508_aux

theorem PEqualNP.Outside.L_meta_76508 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27096059755 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76508_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76508_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
