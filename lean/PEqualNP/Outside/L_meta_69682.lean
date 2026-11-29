import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69682_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [22, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [3, 26]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [28, 10]⟩, ⟨.and, [5, 29]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_69682_aux

theorem PEqualNP.Outside.L_meta_69682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29762182643 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69682_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69682_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
