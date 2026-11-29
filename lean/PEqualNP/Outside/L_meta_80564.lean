import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80564_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80564_aux

theorem PEqualNP.Outside.L_meta_80564 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65756949408 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80564_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80564_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
