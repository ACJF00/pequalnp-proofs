import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69678_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [27, 7]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_69678_aux

theorem PEqualNP.Outside.L_meta_69678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45479902167 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69678_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69678_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
