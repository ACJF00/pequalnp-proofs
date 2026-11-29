import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76424_aux

def circ : Circuit :=
  ⟨[⟨.or, [10, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 25]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76424_aux

theorem PEqualNP.Outside.L_meta_76424 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31557400624 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76424_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76424_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
