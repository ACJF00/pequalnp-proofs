import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80986_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [25, 9]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80986_aux

theorem PEqualNP.Outside.L_meta_80986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59487545376 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80986_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80986_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
