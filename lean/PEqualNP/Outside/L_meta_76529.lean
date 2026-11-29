import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76529_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [26, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 29]⟩], 32⟩

end PEqualNP.Outside.L_meta_76529_aux

theorem PEqualNP.Outside.L_meta_76529 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58943721470 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76529_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76529_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
